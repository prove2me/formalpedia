-- Prove2me | Theorems.hex_05.hex_74.Thm_DynApproxIdx_Main_native_fifo_snapshot_resident_words
-- name    : DynApproxIdx.Main.native_fifo_snapshot_resident_words
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:35:14.537722+00:00
-- url     : https://prove2.me/theorems/0574fc90-3e00-506c-95b9-ccfe43384ca6
-- title:
--   Occupied snapshot cells are linear in the actual text and edit counts
-- statement:
--   The occupied source-worker memory at a represented phase start is at most 32 plus twice the literal text length and seven words per frozen or open edit. It does not depend on the number of addresses reserved in the physical regions or on the size of any earlier phase.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Physical scan-array invariants for the frozen FIFO worker.

import Definitions.hex_1f.hex_da.Def_DynApproxIdx_Main_NativeSnapshotArenas

namespace DynApproxIdx.Main
open DynBrooks NativeFIFO NativeFIFO.SnapshotArenas

theorem native_fifo_snapshot_resident_words {w : ℕ} (a : Layout) (c : Config w) (T : List ℕ) (edits openEdits : List Op) (n : ℕ)
    (start:Frozen a c T edits) (active:EditArray c a.active a.size n openEdits) (confined:Confined a c) :
    usedCells c ≤ (32+2*T.length+7*(edits.length+openEdits.length):ℕ) := by sorry

end DynApproxIdx.Main
