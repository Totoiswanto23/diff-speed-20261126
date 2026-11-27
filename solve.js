// Variant D: buf + Object interning + running indices
const KEEP = '=', DELETE = '-', INSERT = '+', CONTEXT = 3;
function editRuns(A, B, n, m) {
  if (n === 0 && m === 0) return [];
  const W = n + m + 1, off = n + m;
  let vp = new Int32Array(2 * W + 1).fill(-1);
  let vc = new Int32Array(2 * W + 1).fill(-1);
  const trace = [];
  let x = 0, y = 0;
  while (x < n && y < m && A[x] === B[y]) { x++; y++; }
  vp[off] = x;
  const row0 = new Int32Array(1); row0[0] = x; trace.push(row0);
  if (x >= n && y >= m) return [{ kind: KEEP, count: x }];
  let D = -1;
  for (let d = 1; d <= n + m; d++) {
    const row = new Int32Array(2 * d + 1);
    let done = false;
    let vi = off - d - 1; // vp index for k-1
    let ri = 0; // row index for k
    for (let k = -d; k <= d; k += 2, vi += 2, ri += 2) {
      const vDelSrc = vp[vi];
      const vInsSrc = vp[vi + 2];
      const delX = vDelSrc >= 0 && vDelSrc + 1 <= n ? vDelSrc + 1 : -1;
      const insX = vInsSrc >= 0 && vInsSrc - k <= m ? vInsSrc : -1;
      let xx;
      if (delX < 0 && insX < 0) { row[ri] = -1; vc[vi + 1] = -1; continue; }
      xx = delX >= insX ? delX : insX;
      let yy = xx - k;
      while (xx < n && yy < m && A[xx] === B[yy]) { xx++; yy++; }
      row[ri] = xx;
      vc[vi + 1] = xx;
      if (xx >= n && yy >= m) { D = d; done = true; break; }
    }
    trace.push(row);
    const tmp = vp; vp = vc; vc = tmp;
    if (done) break;
  }
  if (D < 0) throw new Error('no end');
  const ops = [];
  let cx = n, cy = m;
  for (let d = D; d >= 1; d--) {
    const k = cx - cy, prev = trace[d - 1], pi = d - 1;
    const vDel = k - 1 >= -pi && k - 1 <= pi ? prev[k - 1 + pi] : -1;
    const vIns = k + 1 >= -pi && k + 1 <= pi ? prev[k + 1 + pi] : -1;
    const delX = vDel >= 0 && vDel + 1 <= n ? vDel + 1 : -1;
    const insX = vIns >= 0 && vIns - k <= m ? vIns : -1;
    const ins = insX > delX;
    let px, py;
    if (ins) { px = vIns; py = px - (k + 1); const keeps = cx - px; if (keeps > 0) ops.push([KEEP, keeps]); ops.push([INSERT, 1]); cx = px; cy = py; }
    else { px = vDel; py = px - (k - 1); const keeps = cx - (px + 1); if (keeps > 0) ops.push([KEEP, keeps]); ops.push([DELETE, 1]); cx = px; cy = py; }
  }
  if (cx > 0) ops.push([KEEP, cx]);
  const runs = [];
  for (let i = ops.length - 1; i >= 0; i--) {
    const [kind, count] = ops[i];
    const last = runs[runs.length - 1];
    if (last !== undefined && last.kind === kind) last.count += count;
    else runs.push({ kind, count });
  }
  return runs;
}
function written(op, part, hasNl) { return hasNl ? op + part + '\n' : op + part + '\n%\n'; }
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') throw new TypeError('bad input');
  const partsA = input.old.split('\n'), partsB = input.new.split('\n');
  const n = partsA[partsA.length - 1] === '' ? partsA.length - 1 : partsA.length;
  const m = partsB[partsB.length - 1] === '' ? partsB.length - 1 : partsB.length;
  const ids = Object.create(null); let nextId = 0;
  const A = new Int32Array(n);
  for (let i = 0; i < n; i++) { const part = partsA[i]; let id = ids[part]; if (id === undefined) { id = nextId++; ids[part] = id; } A[i] = (id << 1) | (i < partsA.length - 1 ? 1 : 0); }
  const B = new Int32Array(m);
  for (let i = 0; i < m; i++) { const part = partsB[i]; let id = ids[part]; if (id === undefined) { id = nextId++; ids[part] = id; } B[i] = (id << 1) | (i < partsB.length - 1 ? 1 : 0); }
  let prefix = 0; while (prefix < n && prefix < m && A[prefix] === B[prefix]) prefix++;
  let suffix = 0; while (suffix < n - prefix && suffix < m - prefix && A[n - 1 - suffix] === B[m - 1 - suffix]) suffix++;
  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  runs.push(...editRuns(A.subarray(prefix, n - suffix), B.subarray(prefix, m - suffix), n - prefix - suffix, m - prefix - suffix));
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });
  const changes = []; let o = 0, p = 0, deleted = 0, inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) { o += r.count; p += r.count; continue; }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) { c = { o, p, dels: 0, ins: 0 }; changes.push(c); }
    if (r.kind === DELETE) { c.dels += r.count; o += r.count; deleted += r.count; }
    else { c.ins += r.count; p += r.count; inserted += r.count; }
  }
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  const nlA = partsA.length - 1, nlB = partsB.length - 1;
  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0], last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written(KEEP, partsA[at], at < nlA));
      for (let i = 0; i < c.dels; i++) out.push(written(DELETE, partsA[c.o + i], c.o + i < nlA));
      for (let i = 0; i < c.ins; i++) out.push(written(INSERT, partsB[c.p + i], c.p + i < nlB));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written(KEEP, partsA[at], at < nlA));
  }
  return out.join('');
}
