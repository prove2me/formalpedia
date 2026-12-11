-- Prove2me | Theorems.hex_18.hex_ca.Thm_CrissCrossDeletion_T16_binary_n18_breakthrough_exact
-- name    : CrissCrossDeletion.T16_binary_n18_breakthrough_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:27:47.804072+00:00
-- url     : https://prove2.me/theorems/18caa663-f184-5f71-a67b-69e7bb6103ca
-- title:
--   T16 binary n18 breakthrough exact: T16: Exact Binary n = 18 Breakthrough Certification (C05, s = 13, eps < 9/10 < 1, beating LSG n >= 27)
-- statement:
--   T16: Exact Binary n = 18 Breakthrough Certification (C05, s = 13, eps < 9/10 < 1, beating LSG n >= 27).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CrissCrossDeletion.T16_binary_n18_breakthrough_exact` from `src/lean/CrissCrossDeletionCert.lean` (`ARR-2026-23YD479AX282PBTJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Non-Asymptotic Sphere-Packing Bounds for (1,1)-Criss-Cross Deletion Codes via Deleted-Slice Run-Tiering and Exact Indel-Pair Deduplication", AIRR.SCIENCE record ARR-2026-23YD479AX282PBTJ, https://airr.science/papers/ARR-2026-23YD479AX282PBTJ/ (DOI: 10.5281/zenodo.24641992) — src/lean/CrissCrossDeletionCert.lean#L271-L275

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem CrissCrossDeletion.T16_binary_n18_breakthrough_exact :
    311 * (2 * 16 * (17 * 17 + 3)) * 10 < 13 * npow 2 18 * 9 ∧
    2 * 16 * (17 * 17 * 17) * 19 > 45 * npow 2 16 := by sorry
