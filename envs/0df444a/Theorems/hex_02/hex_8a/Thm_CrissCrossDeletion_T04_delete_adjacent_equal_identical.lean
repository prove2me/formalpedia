-- Prove2me | Theorems.hex_02.hex_8a.Thm_CrissCrossDeletion_T04_delete_adjacent_equal_identical
-- name    : CrissCrossDeletion.T04_delete_adjacent_equal_identical
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:26:12.205387+00:00
-- url     : https://prove2.me/theorems/028ae9ef-4b52-5c11-ad72-87b94f07472a
-- title:
--   T04 delete adjacent equal identical: T04: Deleting two adjacent equal symbols yields identical lists
-- statement:
--   T04: Deleting two adjacent equal symbols yields identical lists.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CrissCrossDeletion.T04_delete_adjacent_equal_identical` from `src/lean/CrissCrossDeletionCert.lean` (`ARR-2026-23YD479AX282PBTJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Non-Asymptotic Sphere-Packing Bounds for (1,1)-Criss-Cross Deletion Codes via Deleted-Slice Run-Tiering and Exact Indel-Pair Deduplication", AIRR.SCIENCE record ARR-2026-23YD479AX282PBTJ, https://airr.science/papers/ARR-2026-23YD479AX282PBTJ/ (DOI: 10.5281/zenodo.24641992) — src/lean/CrissCrossDeletionCert.lean#L105-L114

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem CrissCrossDeletion.T04_delete_adjacent_equal_identical (k : Nat) (a : Nat) (pre suf : List Nat)
    (hk : k = pre.length) :
    deleteAt k (pre ++ a :: a :: suf) = deleteAt (k + 1) (pre ++ a :: a :: suf) := by sorry
