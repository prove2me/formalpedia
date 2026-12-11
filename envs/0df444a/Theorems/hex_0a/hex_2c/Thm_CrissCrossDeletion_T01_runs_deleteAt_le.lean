-- Prove2me | Theorems.hex_0a.hex_2c.Thm_CrissCrossDeletion_T01_runs_deleteAt_le
-- name    : CrissCrossDeletion.T01_runs_deleteAt_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:28:17.414529+00:00
-- url     : https://prove2.me/theorems/0a2c59cd-d17b-5f3d-8a7a-6b0772a36d53
-- title:
--   T01 runs delete At le: T01: Constructive Run-Monotonicity Under Single Deletion (Core Lemma for Theorem 2!):
-- statement:
--   T01: Constructive Run-Monotonicity Under Single Deletion (Core Lemma for Theorem 2!):
--       Deleting ANY element at ANY index k from ANY list w NEVER increases its number of runs.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CrissCrossDeletion.T01_runs_deleteAt_le` from `src/lean/CrissCrossDeletionCert.lean` (`ARR-2026-23YD479AX282PBTJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Non-Asymptotic Sphere-Packing Bounds for (1,1)-Criss-Cross Deletion Codes via Deleted-Slice Run-Tiering and Exact Indel-Pair Deduplication", AIRR.SCIENCE record ARR-2026-23YD479AX282PBTJ, https://airr.science/papers/ARR-2026-23YD479AX282PBTJ/ (DOI: 10.5281/zenodo.24641992) — src/lean/CrissCrossDeletionCert.lean#L38-L81

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem CrissCrossDeletion.T01_runs_deleteAt_le (k : Nat) (w : List Nat) : runs (deleteAt k w) ≤ runs w := by sorry
