-- Prove2me | Theorems.hex_03.hex_20.Thm_DynApproxIdx_Main_snapshot_merge_record_ram
-- name    : DynApproxIdx.Main.snapshot_merge_record_ram
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:49:19.475473+00:00
-- url     : https://prove2.me/theorems/03209bf2-6f0c-5460-a100-e059c3a4afe1
-- title:
--   Constant-time word-RAM transition for merging two compressed edit scans
-- statement:
--   Represent a forward edit scan by copy runs, deletion runs and literal letters. A concrete word-RAM block looks at the two front records, consumes one of them, shortens the other when necessary, and emits at most one output record. The resulting recurrence is precisely the counted composition of the two scans. The block takes at most twenty instructions in every case, including zero-length runs, either empty input and unequal partially consumed runs. Signed arithmetic applies only to counts, so the data letters may use the full word. Every intermediate state changes at most five fixed memory registers and preserves all I/O and randomness.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Finite word-RAM arithmetic for the balanced reconstruction of a frozen phase snapshot.

import Definitions.hex_6e.hex_b8.Def_DynApproxIdx_Main_SnapshotMergeRAM

namespace DynApproxIdx.Main

theorem snapshot_merge_record_ram : SnapshotMergeRAMSpec := by sorry

end DynApproxIdx.Main
