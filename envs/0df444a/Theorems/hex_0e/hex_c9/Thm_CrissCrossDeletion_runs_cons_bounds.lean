-- Prove2me | Theorems.hex_0e.hex_c9.Thm_CrissCrossDeletion_runs_cons_bounds
-- name    : CrissCrossDeletion.runs_cons_bounds
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:25:50.314263+00:00
-- url     : https://prove2.me/theorems/0ec991ad-1c8c-57ba-ab49-1d25317fa3cc
-- title:
--   Runs cons bounds: Helper: runs of a cons is bounded by 1 + runs of the tail, and >= runs of the tail
-- statement:
--   Helper: runs of a cons is bounded by 1 + runs of the tail, and >= runs of the tail.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CrissCrossDeletion.runs_cons_bounds` from `src/lean/CrissCrossDeletionCert.lean` (`ARR-2026-23YD479AX282PBTJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Non-Asymptotic Sphere-Packing Bounds for (1,1)-Criss-Cross Deletion Codes via Deleted-Slice Run-Tiering and Exact Indel-Pair Deduplication", AIRR.SCIENCE record ARR-2026-23YD479AX282PBTJ, https://airr.science/papers/ARR-2026-23YD479AX282PBTJ/ (DOI: 10.5281/zenodo.24641992) — src/lean/CrissCrossDeletionCert.lean#L27-L36

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem CrissCrossDeletion.runs_cons_bounds (a : Nat) (xs : List Nat) :
    runs xs ≤ runs (a :: xs) ∧ runs (a :: xs) ≤ 1 + runs xs := by sorry
