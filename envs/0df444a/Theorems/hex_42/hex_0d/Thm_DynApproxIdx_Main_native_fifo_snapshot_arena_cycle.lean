-- Prove2me | Theorems.hex_42.hex_0d.Thm_DynApproxIdx_Main_native_fifo_snapshot_arena_cycle
-- name    : DynApproxIdx.Main.native_fifo_snapshot_arena_cycle
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:35:10.926682+00:00
-- url     : https://prove2.me/theorems/420dcc60-d659-5e4d-83f1-f37da27c4e25
-- title:
--   Physical snapshot buffers rotate after a bounded reconstruction
-- statement:
--   The numerical phase seed and the five represented sparse array regions suffice for the complete real reconstruction. At the half-phase deadline the target contains precisely the edited literal text. The entire previous text, frozen edit log and scratch arrays are zero, so the two pairs may exchange roles at any later scale. The old active log is precisely the next frozen input. The global word-width condition suffices for all addresses and the all-prefix work and resident-cell bounds depend on the input volumes.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Physical scan-array invariants for the frozen FIFO worker.

import Definitions.hex_1f.hex_da.Def_DynApproxIdx_Main_NativeSnapshotArenas

namespace DynApproxIdx.Main
open DynBrooks NativeFIFO NativeFIFO.SnapshotArenas

theorem native_fifo_snapshot_arena_cycle (worker : FrozenSnapshotSpec) (k w : ℕ) (σ : List Op) (wide:12*widthReq k σ ≤ w)
    (swapped : Bool) (old now : ℕ) (T : List ℕ) (edits openEdits : List Op)
    (current : 2 ≤ now) (drift:old ≤ now+phaseLength old) (before:T.length ≤ old)
    (arrivals:edits.length ≤ phaseLength old) (global:old ≤ maxLen k σ) (η : ℕ→BitVec w) (c : Config w) :
    let a:=physical w swapped; let next:=edits.foldl (fun x o=>o.apply x) T;
    Seed a c T edits → Frozen a c T edits → EditArray c a.active a.size next.length openEdits → Confined a c →
    ∃ steps, steps  ≤  ((phaseLength now+1)/2)*(131072*(1+Nat.clog 2 now)) ∧
      (∀ j < steps,jobRunning seededSnapshot (run seededSnapshot η c j)) ∧
      let d:=run seededSnapshot η c steps;
      d.pc=280 ∧ IsCompleted seededSnapshot d ∧ Rebuilt a d next ∧
      Frozen a.rotate d next openEdits ∧ EditArray d a.rotate.active a.size (openEdits.foldl TextScan.nextLength next.length) [] ∧
      Confined a.rotate d ∧
      ∀ j  ≤  steps,let z:=run seededSnapshot η c j;z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
        usedCells z ≤ usedCells c+(115+45*(2^Nat.clog 2 edits.length)+2*T.length:ℕ) := by sorry

end DynApproxIdx.Main
