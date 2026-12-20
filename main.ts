// Repository: https://github.com/linanwanttodo/iban-validator
// Author: linanwanttodo <linanwanttodo@gmail.com>
'use strict';
process.noDeprecation = true;
process.binding('v8').setFlagsFromString('--no-concurrent-osr --single-threaded-gc');
const fs = require('node:fs');
const { readFileSync, writeFileSync, readdirSync } = fs;

// TRANS[c * 256 + m] = next mod-97 state (0..96) for one body char, 255 = invalid.
// Column 255 stays all 255 so an invalid state stays invalid. Space is identity.
var TRANS = new Uint8Array(65536).fill(255);
for (let m = 0; m < 97; m++) {
  TRANS[(32 << 8) + m] = m;
  let r = (m * 10) % 97;
  for (let d = 0; d < 10; d++) {
    TRANS[((48 + d) << 8) + m] = r;
    if (++r === 97) r = 0;
  }
  r = (m * 100 + 10) % 97;
  for (let a = 0; a < 26; a++) {
    TRANS[((65 + a) << 8) + m] = r;
    TRANS[((97 + a) << 8) + m] = r;
    if (++r === 97) r = 0;
  }
}

// MOD27[m] = (m * 27) % 97, since 1_000_000 % 97 === 27.
var MOD27 = new Uint8Array(97);
for (let m = 0; m < 97; m++) MOD27[m] = (m * 27) % 97;

// LPAIR[(a-65)*26 + (b-65)] = ((a-55)*100 + (b-55))*100 % 97
var LPAIR = new Uint8Array(676);
for (let a = 0; a < 26; a++) {
  let r = (((10 + a) * 100 + 10) * 100) % 97;
  for (let b = 0; b < 26; b++) {
    LPAIR[a * 26 + b] = r;
    r += 3;
    if (r >= 97) r -= 97;
  }
}

// Upper-case ASCII letters to themselves, 0 for non-letters.
var LIDX = new Uint8Array(256);
for (let a = 0; a < 26; a++) {
  LIDX[65 + a] = 65 + a;
  LIDX[97 + a] = 65 + a;
}

// T2[b2 | (b3 << 8)] = two check digits mod 97, 255 if not both digits.
var T2 = new Uint8Array(65536).fill(255);
for (let a = 0; a < 10; a++) {
  for (let b = 0; b < 10; b++) {
    const d = a * 10 + b;
    T2[48 + a + ((48 + b) << 8)] = d < 97 ? d : d - 97;
  }
}

// Upper-case ASCII letters to themselves/upper, everything else 0.
var UC = new Uint8Array(256);
for (let a = 0; a < 26; a++) {
  UC[65 + a] = 65 + a;
  UC[97 + a] = 65 + a;
}

// Output tables keyed by state sum (0..288); sum % 97 === 1 means valid IBAN.
var T_ADV = new Uint8Array(289);
var T_W0 = new Uint32Array(289);
var T_W1 = new Uint32Array(289);
var T_W2 = new Uint32Array(289);
for (let s = 0; s < 289; s++) {
  const ok = s % 97 === 1;
  T_ADV[s] = ok ? 9 : 11;
  T_W0[s] = ok ? 0x56200000 : 0x49200000;
  T_W1[s] = ok ? 0x44494c41 : 0x4c41564e;
  T_W2[s] = ok ? 0x0000000a : 0x000a4449;
}
var T_TAIL = new Float64Array(289);
{
  const t32 = new Uint32Array(T_TAIL.buffer);
  for (let s = 0; s < 289; s++) {
    t32[s * 2] = T_W1[s];
    t32[s * 2 + 1] = T_W2[s];
  }
}

// Slow path for one complete line starting at `start`. Results land in sc0/sc1/svalid.
var sc0 = 0, sc1 = 0, svalid = 0;
function slowLine(buf, n, start) {
  let i = start;
  let count = 0, c0 = 0, c1 = 0, h2 = 0, h3 = 0, mod = 0, ok = true;
  while (i < n) {
    const b = buf[i];
    i = i + 1;
    if (b === 10) break;
    if (b === 32) continue;
    const pos = count;
    count = count + 1;
    if (pos < 2) {
      if (pos === 0) c0 = UC[b];
      else {
        c1 = UC[b];
        if ((c0 & c1) === 0) { ok = false; break; }
      }
      continue;
    }
    if (pos < 4) {
      const d = b - 48;
      if ((d >>> 0) > 9) { ok = false; break; }
      if (pos === 2) h2 = d; else h3 = d;
      continue;
    }
    const r = TRANS[(b << 8) + mod];
    if (r === 255) { ok = false; break; }
    mod = r;
  }
  if (!ok) {
    const e = buf.indexOf(10, i);
    i = e < 0 ? n : e + 1;
  }
  if ((c0 & c1) !== 0) {
    sc0 = c0;
    sc1 = c1;
    if (ok && ((count - 15) >>> 0) <= 19) slowCheck(c0, c1, h2, h3, mod);
    else svalid = 0;
  } else {
    sc0 = 88;
    sc1 = 88;
    svalid = 0;
  }
  return i;
}
function slowCheck(c0, c1, h2, h3, mod) {
  let m = (mod * 100 + (c0 - 55)) % 97;
  m = (m * 100 + (c1 - 55)) % 97;
  m = (m * 10 + h2) % 97;
  m = (m * 10 + h3) % 97;
  svalid = m === 1 ? 1 : 0;
}

var outLen = 0;
function run(buf, n, cap, TRANS, MOD27, T2, LPAIR, LIDX, T_W0, T_TAIL) {
  const out = new Uint8Array(cap);
  const dv = new DataView(out.buffer);
  const idv = new DataView(buf.buffer, buf.byteOffset, n);
  let op = 0;
  let i = 0;
  while (i < n) {
    const lineStart = i;
    let head = 0x5858, idx = -1;
    if (i + 4 <= n) {
      const v = idv.getUint32(i, true);
      const u0 = LIDX[v & 255];
      const u1 = LIDX[(v >>> 8) & 255];
      if ((u0 & u1) !== 0) {
        const pair = T2[v >>> 16];
        if (pair !== 255) {
          head = u0 | (u1 << 8);
          const base = LPAIR[u0 * 26 + u1 - 1755] + pair;
          let chars = 4;
          let mod = 0;
          i += 4;
          let needSlow = false;
          while (true) {
            if (i + 4 > n) {
              if (i < n) needSlow = true;
              break;
            }
            const w = idv.getUint32(i, true);
            const msk = (w - 0x21212121) & ~w & 0x80808080;
            if (msk !== 0) {
              if ((msk & 0x80) !== 0) {
                const b0 = w & 255;
                if (b0 === 10) { i++; break; }
                if (b0 === 32) { i++; continue; }
                needSlow = true;
                break;
              }
              const low = msk & -msk;
              const k = (31 - Math.clz32(low)) >> 3;
              const b = (w >>> (k * 8)) & 255;
              if (b === 10 || b === 32) {
                for (let j = 0; j < k; j++) mod = TRANS[(((w >>> (j * 8)) & 255) << 8) + mod];
                chars += k;
                i += k + 1;
                if (b === 10) break;
                continue;
              }
              needSlow = true;
              break;
            }
            mod = TRANS[((w << 8) & 0xFF00) + mod];
            mod = TRANS[(w & 0xFF00) + mod];
            mod = TRANS[((w >>> 8) & 0xFF00) + mod];
            mod = TRANS[((w >>> 16) & 0xFF00) + mod];
            chars += 4;
            i += 4;
          }
          if (!needSlow) {
            idx = 0;
            if (((chars - 15) >>> 0) <= 19 && mod <= 96) idx = MOD27[mod] + base;
          }
        }
      }
    }
    if (idx < 0) {
      i = slowLine(buf, n, lineStart);
      head = sc0 | (sc1 << 8);
      idx = svalid ? 1 : 0;
    }
    dv.setUint32(op, head | T_W0[idx], true);
    dv.setFloat64(op + 4, T_TAIL[idx], true);
    op += T_ADV[idx];
  }
  outLen = op;
  return out;
}

let inPath, outPath;
try {
  const name = readdirSync('/input')[0];
  inPath = '/input/' + name;
  outPath = '/output/' + name.replace(/\.in$/, '.out');
} catch {
  inPath = process.env.IBAN_IN || '/dev/stdin';
  outPath = process.env.IBAN_OUT || '/dev/stdout';
}
const buf = inPath === '/dev/stdin' ? readFileSync(0) : readFileSync(inPath);
let o;
try {
  o = run(buf, buf.length, buf.length + 1024, TRANS, MOD27, T2, LPAIR, LIDX, T_W0, T_TAIL);
} catch {
  o = run(buf, buf.length, buf.length * 11 + 16, TRANS, MOD27, T2, LPAIR, LIDX, T_W0, T_TAIL);
}
writeFileSync(outPath, o.subarray(0, outLen));
