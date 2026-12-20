import { readFileSync, writeFileSync, readdirSync, openSync, closeSync, readSync, writeSync, fstatSync } from 'node:fs';
import { Worker, isMainThread, parentPort, workerData } from 'node:worker_threads';

// ---------- lookup tables ----------
// TRANS[m*256 + c] = next mod97 state (0..96), 255 = invalid body char
const TRANS = new Uint8Array(256 * 256).fill(255);
for (let m = 0; m < 97; m++) {
  const off = m << 8;
  for (let d = 0; d < 10; d++) TRANS[off + 48 + d] = (m * 10 + d) % 97;
  for (let a = 0; a < 26; a++) {
    const v = 10 + a;
    const r = (m * 100 + v) % 97;
    TRANS[off + 65 + a] = r;
    TRANS[off + 97 + a] = r;
  }
}
const MOD27 = new Uint8Array(97);
for (let m = 0; m < 97; m++) MOD27[m] = (m * 27) % 97;
const LPAIR = new Uint8Array(26 * 26);
for (let a = 0; a < 26; a++) for (let b = 0; b < 26; b++) {
  LPAIR[a * 26 + b] = (((10 + a) * 100 + (10 + b)) * 100) % 97;
}
const DPAIR = new Uint8Array(100);
for (let d = 0; d < 100; d++) DPAIR[d] = d % 97;
const UC = new Uint8Array(256);
for (let a = 0; a < 26; a++) { UC[65 + a] = 65 + a; UC[97 + a] = 65 + a; }
const T_ADV = new Uint8Array(289);
const T_W0 = new Uint32Array(289);
const T_W1 = new Uint32Array(289);
const T_W2 = new Uint32Array(289);
for (let s = 0; s < 289; s++) {
  const ok = s % 97 === 1;
  T_ADV[s] = ok ? 9 : 11;
  T_W0[s] = ok ? 0x56200000 : 0x49200000;
  T_W1[s] = ok ? 0x44494c41 : 0x4c41564e;
  T_W2[s] = ok ? 0x0000000a : 0x000a4449;
}

const W_XX0 = 0x49205858, W_XX1 = 0x4c41564e, W_XX2 = 0x000a4449;
const W_V0 = 0x56200000, W_V1 = 0x44494c41;
const W_I0 = 0x49200000;

function processRange(buf: Uint8Array, n: number, initialAb?: ArrayBuffer | SharedArrayBuffer) {
  let cap = initialAb ? initialAb.byteLength : Math.max(1 << 20, Math.floor(n * 0.55) + 64);
  let ab: ArrayBuffer | SharedArrayBuffer = initialAb ?? new ArrayBuffer(cap);
  let out = new Uint8Array(ab);
  let dv = new DataView(ab);
  const idv = new DataView(buf.buffer, buf.byteOffset, n);
  let op = 0;
  let i = 0;
  while (i < n) {
    let p = 0, c0 = 0, c1 = 0, h2 = 0, h3 = 0, mod = 0;
    if (i + 4 <= n) {
      const v = idv.getUint32(i, true);
      const u0 = UC[v & 255], u1 = UC[(v >>> 8) & 255];
      if (u0 !== 0 && u1 !== 0) {
        const d2 = ((v >>> 16) & 255) - 48, d3 = (v >>> 24) - 48;
        if ((d2 >>> 0) <= 9 && (d3 >>> 0) <= 9) {
          c0 = u0; c1 = u1; h2 = d2; h3 = d3; p = 4; i += 4;
        }
      }
    }
    if (p !== 4) {
      parse: {
        let c;
        while (i < n) {
          c = buf[i++];
          if (c === 10) break parse;
          if (c === 32) continue;
          const u = c >= 97 && c <= 122 ? c - 32 : c;
          if (u < 65 || u > 90) { p = -1; break; }
          c0 = u; p = 1; break;
        }
        if (p !== 1) {
          if (p < 0 && i < n) { const e = buf.indexOf(10, i); i = e < 0 ? n : e + 1; }
          break parse;
        }
        while (i < n) {
          c = buf[i++];
          if (c === 10) break parse;
          if (c === 32) continue;
          const u = c >= 97 && c <= 122 ? c - 32 : c;
          if (u < 65 || u > 90) { p = -1; break; }
          c1 = u; p = 2; break;
        }
        if (p !== 2) {
          if (p < 0 && i < n) { const e = buf.indexOf(10, i); i = e < 0 ? n : e + 1; }
          break parse;
        }
        while (i < n) {
          c = buf[i++];
          if (c === 10) break parse;
          if (c === 32) continue;
          const d = c - 48;
          if (d < 0 || d > 9) { p = -1; break; }
          h2 = d; p = 3; break;
        }
        if (p !== 3) {
          if (p < 0 && i < n) { const e = buf.indexOf(10, i); i = e < 0 ? n : e + 1; }
          break parse;
        }
        while (i < n) {
          c = buf[i++];
          if (c === 10) break parse;
          if (c === 32) continue;
          const d = c - 48;
          if (d < 0 || d > 9) { p = -1; break; }
          h3 = d; p = 4; break;
        }
        if (p !== 4) {
          if (p < 0 && i < n) { const e = buf.indexOf(10, i); i = e < 0 ? n : e + 1; }
          break parse;
        }
      }
    }
    let base = 0;
    if (p === 4) {
      const bstart = i;
      let spaces = 0;
      base = LPAIR[(c0 - 65) * 26 + (c1 - 65)] + DPAIR[h2 * 10 + h3];
      let tailV = 0, tailMask = 0;
      while (i + 4 <= n) {
        const v = idv.getUint32(i, true);
        const msk = (v - 0x21212121) & ~v & 0x80808080;
        if (msk !== 0) { tailV = v; tailMask = msk; break; }
        mod = TRANS[(mod << 8) + (v & 255)];
        mod = TRANS[(mod << 8) + ((v >>> 8) & 255)];
        mod = TRANS[(mod << 8) + ((v >>> 16) & 255)];
        mod = TRANS[(mod << 8) + (v >>> 24)];
        i += 4;
      }
      let ended = false;
      if (tailMask !== 0) {
        const low = tailMask & -tailMask;
        const k = (31 - Math.clz32(low)) >> 3;
        if (((tailV >>> (k << 3)) & 255) === 10) {
          const m0 = mod;
          const m1 = TRANS[(m0 << 8) + (tailV & 255)];
          const m2 = TRANS[(m1 << 8) + ((tailV >>> 8) & 255)];
          const m3 = TRANS[(m2 << 8) + ((tailV >>> 16) & 255)];
          mod = ((m0 | (m1 << 8) | (m2 << 16) | (m3 << 24)) >>> (k << 3)) & 255;
          i += k + 1;
          ended = true;
        }
      }
      if (!ended) {
        while (i < n) {
          const c = buf[i++];
          if (c === 10) break;
          if (c === 32) { spaces++; continue; }
          mod = TRANS[(mod << 8) + c];
        }
      }
      let raw = i - bstart;
      if (buf[i - 1] === 10) raw--;
      p = 4 + raw - spaces;
    }

    let idx = 0;
    if (((p - 15) >>> 0) <= 19 && mod <= 96) {
      idx = MOD27[mod] + base;
    }
    if (c1 === 0) { c0 = 88; c1 = 88; idx = 0; }

    if (op + 12 > cap) {
      cap *= 2;
      const nab = new ArrayBuffer(cap);
      new Uint8Array(nab).set(out.subarray(0, op));
      ab = nab; out = new Uint8Array(ab); dv = new DataView(ab);
    }
    dv.setUint32(op, c0 | (c1 << 8) | T_W0[idx], true);
    dv.setUint32(op + 4, T_W1[idx], true);
    dv.setUint32(op + 8, T_W2[idx], true);
    op += T_ADV[idx];
  }
  return { ab, len: op };
}

function readRange(path: string, start: number, len: number) {
  const u8 = new Uint8Array(len);
  if (len === 0) return u8;
  const fd = openSync(path, 'r');
  let off = 0;
  while (off < len) {
    const want = Math.min(len - off, 1 << 28);
    const r = readSync(fd, u8, off, want, start + off);
    if (r <= 0) break;
    off += r;
  }
  closeSync(fd);
  return u8;
}

function findSplit(fd: number, target: number, n: number) {
  const buf = Buffer.allocUnsafe(1 << 16);
  let pos = target;
  while (pos < n) {
    const want = Math.min(buf.length, n - pos);
    const r = readSync(fd, buf, 0, want, pos);
    if (r <= 0) return n;
    const idx = buf.subarray(0, r).indexOf(10);
    if (idx >= 0) return pos + idx + 1;
    pos += r;
  }
  return n;
}

if (!isMainThread) {
  const { id, inPath, chunks, slots, freeSab, nslots } = workerData as any;
  const free = new Int32Array(freeSab);
  const fd = openSync(inPath, 'r');
  let maxLen = 0;
  for (let t = 0; t < chunks.length; t++) {
    const l = chunks[t][1] - chunks[t][0];
    if (l > maxLen) maxLen = l;
  }
  const inBuf = new Uint8Array(Math.max(1, maxLen));
  let slotIdx = 0;
  for (let t = 0; t < chunks.length; t++) {
    const [start, end] = chunks[t];
    const len = end - start;
    let off = 0;
    while (off < len) {
      const want = Math.min(len - off, 1 << 28);
      const r = readSync(fd, inBuf, off, want, start + off);
      if (r <= 0) break;
      off += r;
    }
    const slot = slotIdx;
    slotIdx++;
    if (slotIdx >= nslots) slotIdx = 0;
    while (Atomics.load(free, slot) === 0) Atomics.wait(free, slot, 0, 1000);
    const sab = slots[slot] as SharedArrayBuffer;
    const res = processRange(inBuf, len, sab);
    if (res.ab === sab) {
      Atomics.store(free, slot, 0);
      (parentPort as any).postMessage({ c: chunks[t][2], len: res.len, slot });
    } else {
      (parentPort as any).postMessage({ c: chunks[t][2], ab: res.ab, len: res.len, slot: -1 }, [res.ab]);
    }
  }
  closeSync(fd);
  (parentPort as any).postMessage({ done: true });
} else {
  let inPath: string, outPath: string;
  try {
    const name = readdirSync('/input')[0];
    inPath = '/input/' + name;
    outPath = '/output/' + name.replace(/\.in$/, '.out');
  } catch {
    inPath = process.env.IBAN_IN || '/dev/stdin';
    outPath = process.env.IBAN_OUT || '/dev/stdout';
  }

  const isStdin = inPath === '/dev/stdin';
  const fd = isStdin ? 0 : openSync(inPath, 'r');
  const st = fstatSync(fd);
  const closeFd = () => { if (!isStdin) closeSync(fd); };
  const n = st.size;
  const tune = process.env.IBAN_TUNE;
  let nw = 4;
  if (tune) nw = parseInt(tune) || 1;
  else if (n < (64 << 20)) nw = 1;
  if (isStdin || outPath === '/dev/stdout') nw = 1;
  if (nw > 4) nw = 4;
  if (!st.isFile()) {
    const data = readFileSync(fd);
    closeFd();
    const res = processRange(data, data.length);
    writeFileSync(outPath, new Uint8Array(res.ab, 0, res.len));
  } else if (n === 0) {
    closeFd();
    writeFileSync(outPath, new Uint8Array(0));
  } else if (nw <= 1) {
    closeFd();
    const data = readFileSync(inPath);
    const res = processRange(data, data.length);
    writeFileSync(outPath, new Uint8Array(res.ab, 0, res.len));
  } else {
    const CH = parseInt(process.env.IBAN_CH || '') || (2 << 20);
    const M = Math.max(1, Math.ceil(n / CH));
    const bounds = [0];
    let prev = 0;
    for (let i = 1; i < M; i++) {
      let target = Math.floor((n * i) / M);
      if (target <= prev) continue;
      const b = findSplit(fd, target, n);
      if (b > prev) {
        bounds.push(b);
        prev = b;
        if (b >= n) break;
      }
    }
    if (bounds[bounds.length - 1] < n) bounds.push(n);
    closeSync(fd);
    // build per-worker chunk lists (round robin)
    const wchunks: any[][] = [];
    for (let k = 0; k < nw; k++) wchunks.push([]);
    for (let c = 0; c + 1 < bounds.length; c++) {
      wchunks[c % nw].push([bounds[c], bounds[c + 1], c]);
    }
    const totalChunks = bounds.length - 1;
    const outFd = openSync(outPath, 'w');
    const NSLOT = 4;
    const slotSabs: SharedArrayBuffer[][] = [];
    const frees: Int32Array[] = [];
    let written = 0, doneWorkers = 0;
    let resolveAll: () => void;
    const allDone = new Promise<void>((r) => { resolveAll = r; });
    const nextIdx = () => {
      if (written === totalChunks && doneWorkers === nw) resolveAll();
    };
    const writeChunk = (src: any, len: number, k: number, slot: number) => {
      const view = slot >= 0 ? new Uint8Array(slotSabs[k][slot], 0, len) : new Uint8Array(src, 0, len);
      let off = 0;
      while (off < len) off += writeSync(outFd, view, off, len - off);
      written++;
      if (slot >= 0) {
        const fr = frees[k];
        Atomics.store(fr, slot, 1);
        Atomics.notify(fr, slot, 1);
      }
    };
    const pending = new Map<number, { src: any; len: number; k: number; slot: number }>();
    let nextWrite = 0;
    const deliver = (c: number, src: any, len: number, k: number, slot: number) => {
      if (c === nextWrite) {
        writeChunk(src, len, k, slot);
        nextWrite++;
        while (pending.has(nextWrite)) {
          const p = pending.get(nextWrite)!;
          pending.delete(nextWrite);
          writeChunk(p.src, p.len, p.k, p.slot);
          nextWrite++;
        }
      } else {
        pending.set(c, { src, len, k, slot });
      }
    };
    for (let k = nw - 1; k >= 0; k--) {
      if (wchunks[k].length === 0) { doneWorkers++; continue; }
      let maxLen = 0;
      for (const ch of wchunks[k]) {
        const l = ch[1] - ch[0];
        if (l > maxLen) maxLen = l;
      }
      const slotCap = (Math.max(1 << 20, Math.floor(maxLen * 0.55) + 64) + 3) & ~3;
      const slots: SharedArrayBuffer[] = [];
      for (let t = 0; t < NSLOT; t++) slots.push(new SharedArrayBuffer(slotCap));
      const freeSab = new SharedArrayBuffer(NSLOT * 4);
      const free = new Int32Array(freeSab);
      free.fill(1);
      slotSabs[k] = slots;
      frees[k] = free;
      const w = new Worker(new URL(import.meta.url), {
        workerData: { id: k, inPath, chunks: wchunks[k], slots, freeSab, nslots: NSLOT },
      });
      w.on('message', (m: any) => {
        if (m.done) {
          doneWorkers++;
          nextIdx();
        } else {
          if (m.slot >= 0) deliver(m.c, null, m.len, k, m.slot);
          else deliver(m.c, m.ab, m.len, k, -1);
          if (written === totalChunks && doneWorkers === nw) resolveAll();
        }
      });
      w.on('error', (e) => { console.error(e); process.exit(1); });
      w.on('message', (m: any) => { if (m.done) w.terminate(); });
    }
    nextIdx();
    await allDone;
    closeSync(outFd);
  }
}
