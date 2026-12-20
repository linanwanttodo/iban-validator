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
let out = Buffer.allocUnsafe(Math.max(1024, n));
let op = 0;
function ensure(extra) {
  if (op + extra > out.length) {
    const bigger = Buffer.allocUnsafe(Math.max(out.length * 2, op + extra));
    out.copy(bigger, 0, 0, op);
    out = bigger;
  }
}

// Per-line state
let count = 0;      // non-space chars seen
let c0 = 0, c1 = 0; // first two chars, upper-cased
let ok = true;      // pattern still possible
let mod = 0;        // mod-97 of body (chars from position 4)
let h0 = 0, h1 = 0, h2 = 0, h3 = 0; // head values: letter 10-35, digit 0-9
let started = false; // any byte (incl space) on this line

function endLine() {
  ensure(11);
  let valid = false;
  if (c0 >= 65 && c0 <= 90 && c1 >= 65 && c1 <= 90) {
    out[op++] = c0; out[op++] = c1;
    if (ok && count >= 15 && count <= 34) {
      let m = mod % 97;
      m = (m * 100 + (c0 - 55)) % 97;
      m = (m * 100 + (c1 - 55)) % 97;
      m = (m * 10 + h2) % 97;
      m = (m * 10 + h3) % 97;
      valid = m === 1;
    }
  } else {
    out[op++] = 88; out[op++] = 88; // XX
  }
  out[op++] = 32;
  if (valid) {
    out[op++] = 86; out[op++] = 65; out[op++] = 76; out[op++] = 73; out[op++] = 68;
  } else {
    out[op++] = 73; out[op++] = 78; out[op++] = 86; out[op++] = 65;
    out[op++] = 76; out[op++] = 73; out[op++] = 68;
  }
  out[op++] = 10;
  count = 0; c0 = 0; c1 = 0; ok = true; mod = 0;
  h0 = h1 = h2 = h3 = 0; started = false;
}

for (let i = 0; i < n; i++) {
  const b = buf[i];
  if (b === 10) { endLine(); continue; }
  started = true;
  if (b === 32) continue;
  const pos = count++;
  if (pos === 0) { c0 = b >= 97 && b <= 122 ? b - 32 : b; continue; }
  if (pos === 1) { c1 = b >= 97 && b <= 122 ? b - 32 : b; continue; }
  if (!ok) continue;
  if (pos === 2 || pos === 3) {
    if (b < 48 || b > 57) { ok = false; continue; }
    if (pos === 2) h2 = b - 48; else h3 = b - 48;
    continue;
  }
  // body
  if (b >= 48 && b <= 57) {
    mod = mod * 10 + (b - 48); if (mod > 1e13) mod %= 97;
  } else if (b >= 65 && b <= 90) {
    mod = mod * 100 + (b - 55); if (mod > 1e13) mod %= 97;
  } else if (b >= 97 && b <= 122) {
    mod = mod * 100 + (b - 87); if (mod > 1e13) mod %= 97;
  } else {
    ok = false;
  }
}
if (started) endLine();

writeFileSync(outPath, out.subarray(0, op));
