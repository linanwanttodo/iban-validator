import { readFileSync, writeFileSync, readdirSync } from 'node:fs';
let inPath, outPath;
try {
  const name = readdirSync('/input')[0];
  inPath = '/input/' + name;
  outPath = '/output/' + name.replace(/\.in$/, '.out');
} catch {
  inPath = process.env.IBAN_IN || '/dev/stdin';
  outPath = process.env.IBAN_OUT || '/dev/stdout';
}
const buf = readFileSync(inPath);
const n = buf.length;
const val = new Int16Array(256).fill(-1);
const mul = new Uint8Array(256);
for (let d = 0; d < 10; d++) { val[48 + d] = d; mul[48 + d] = 10; }
for (let d = 0; d < 26; d++) {
  val[65 + d] = 10 + d; mul[65 + d] = 100;
  val[97 + d] = 10 + d; mul[97 + d] = 100;
}

let cap = Math.max(1 << 20, (n >> 1) + 12); cap -= cap % 12;
let ab = new ArrayBuffer(cap);
let out8 = new Uint8Array(ab);
let out32 = new Uint32Array(ab);
let op = 0;
let i = 0;
while (i < n) {
  let end = buf.indexOf(10, i);
  if (end < 0) end = n;
  let c0 = 0, c1 = 0, h2 = 0, h3 = 0, stage = 0, xx = 0;
  let j = i;
  if (end - i >= 4) {
    const b0 = buf[i], b1 = buf[i + 1], b2 = buf[i + 2] - 48, b3 = buf[i + 3] - 48;
    const u0 = b0 >= 97 && b0 <= 122 ? b0 - 32 : b0;
    const u1 = b1 >= 97 && b1 <= 122 ? b1 - 32 : b1;
    if (u0 >= 65 && u0 <= 90 && u1 >= 65 && u1 <= 90 && b2 >= 0 && b2 <= 9 && b3 >= 0 && b3 <= 9) {
      c0 = u0; c1 = u1; h2 = b2; h3 = b3; stage = 4; j = i + 4;
    }
  }
  for (; stage !== 4 && j < end; j++) {
    const b = buf[j];
    if (b === 32) continue;
    if (stage === 0) {
      c0 = b >= 97 && b <= 122 ? b - 32 : b;
      if (c0 < 65 || c0 > 90) { xx = 1; break; }
      stage = 1;
    } else if (stage === 1) {
      c1 = b >= 97 && b <= 122 ? b - 32 : b;
      if (c1 < 65 || c1 > 90) { xx = 1; break; }
      stage = 2;
    } else if (stage === 2) {
      const d = b - 48;
      if (d < 0 || d > 9) { stage = 5; break; }
      h2 = d; stage = 3;
    } else {
      const d = b - 48;
      if (d < 0 || d > 9) { stage = 5; break; }
      h3 = d; stage = 4; j++;
      break;
    }
  }
  let valid = false;
  if (stage === 4) {
    let count = 4, ok = 1, mod = 0;

    for (; j < end; j++) {
      const b = buf[j];
      if (b === 32) continue;
      const d0 = b - 48;
      if (d0 >= 0 && d0 <= 9 && j + 1 < end) {
        const d1 = buf[j + 1] - 48;
        if (d1 >= 0 && d1 <= 9) {
          count += 2;
          if (count > 34) { ok = 0; break; }
          mod = mod * 100 + d0 * 10 + d1;
          if (mod > 1e13) mod %= 97;
          j++;
          continue;
        }
      }
      const v = val[b];
      if (v < 0) { ok = 0; break; }
      if (++count > 34) { ok = 0; break; }
      mod = mod * mul[b] + v;
      if (mod > 1e13) mod %= 97;
    }

    if (ok && count >= 15) {
      let m = mod % 97;
      m = (m * 100 + c0 - 55) % 97;
      m = (m * 100 + c1 - 55) % 97;
      m = (m * 10 + h2) % 97;
      m = (m * 10 + h3) % 97;
      valid = m === 1;
    }
  }
  if (op + 12 > cap) {
    const nab = new ArrayBuffer(cap * 2);
    new Uint8Array(nab).set(out8.subarray(0, op));
    ab = nab; out8 = new Uint8Array(ab); out32 = new Uint32Array(ab); cap *= 2;
  }
  const w = op >> 2;
  if (xx || stage < 2) {
    out32[w] = 0x49205858; out32[w + 1] = 0x4c41564e; out32[w + 2] = 0x0a204449;
  } else if (valid) {
    out32[w] = c0 | (c1 << 8) | 0x56200000; out32[w + 1] = 0x44494c41; out32[w + 2] = 0x0a202020;
  } else {
    out32[w] = c0 | (c1 << 8) | 0x49200000; out32[w + 1] = 0x4c41564e; out32[w + 2] = 0x0a204449;
  }
  op += 12;
  i = end + 1;
}
writeFileSync(outPath, out8.subarray(0, op));
