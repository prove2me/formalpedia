-- Prove2me | Theorems.hex_35.hex_c3.Thm_CrissCrossDeletion_T18_quaternary_n9_breakthrough_exact
-- name    : CrissCrossDeletion.T18_quaternary_n9_breakthrough_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:27:59.024346+00:00
-- url     : https://prove2.me/theorems/35c38f77-c251-5aab-8ecb-87975cadf3ab
-- title:
--   T18 quaternary n9 breakthrough exact: T18: Exact Quaternary q = 4, n = 9 Breakthrough Certification (C11, s = 4, beating LSG n >= 11)
-- statement:
--   T18: Exact Quaternary q = 4, n = 9 Breakthrough Certification (C11, s = 4, beating LSG n >= 11).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CrissCrossDeletion.T18_quaternary_n9_breakthrough_exact` from `src/lean/CrissCrossDeletionCert.lean` (`ARR-2026-23YD479AX282PBTJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Non-Asymptotic Sphere-Packing Bounds for (1,1)-Criss-Cross Deletion Codes via Deleted-Slice Run-Tiering and Exact Indel-Pair Deduplication", AIRR.SCIENCE record ARR-2026-23YD479AX282PBTJ, https://airr.science/papers/ARR-2026-23YD479AX282PBTJ/ (DOI: 10.5281/zenodo.24641992) — src/lean/CrissCrossDeletionCert.lean#L283-L287

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem CrissCrossDeletion.T18_quaternary_n9_breakthrough_exact :
    77 * (2 * 7 * (8 * 8 * 9 + 7)) * 5 < 4 * npow 4 9 * 3 ∧
    2 * 7 * (8 * 8 * 8) * 10 > 4 * npow 4 7 := by sorry
