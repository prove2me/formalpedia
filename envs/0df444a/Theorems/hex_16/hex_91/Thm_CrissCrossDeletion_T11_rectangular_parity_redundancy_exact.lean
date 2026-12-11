-- Prove2me | Theorems.hex_16.hex_91.Thm_CrissCrossDeletion_T11_rectangular_parity_redundancy_exact
-- name    : CrissCrossDeletion.T11_rectangular_parity_redundancy_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:27:12.63992+00:00
-- url     : https://prove2.me/theorems/16914896-ace0-5c4d-97bc-b1f0c4d01029
-- title:
--   T11 rectangular parity redundancy exact: T11: Exact Redundancy Formula for Rectangular m x n Arrays
-- statement:
--   T11: Exact Redundancy Formula for Rectangular m x n Arrays.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CrissCrossDeletion.T11_rectangular_parity_redundancy_exact` from `src/lean/CrissCrossDeletionCert.lean` (`ARR-2026-23YD479AX282PBTJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Non-Asymptotic Sphere-Packing Bounds for (1,1)-Criss-Cross Deletion Codes via Deleted-Slice Run-Tiering and Exact Indel-Pair Deduplication", AIRR.SCIENCE record ARR-2026-23YD479AX282PBTJ, https://airr.science/papers/ARR-2026-23YD479AX282PBTJ/ (DOI: 10.5281/zenodo.24641992) — src/lean/CrissCrossDeletionCert.lean#L221-L232

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem CrissCrossDeletion.T11_rectangular_parity_redundancy_exact (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    m * n = (m - 1) * (n - 1) + (m + n - 1) := by sorry
