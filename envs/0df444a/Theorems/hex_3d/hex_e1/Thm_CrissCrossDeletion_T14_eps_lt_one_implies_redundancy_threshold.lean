-- Prove2me | Theorems.hex_3d.hex_e1.Thm_CrissCrossDeletion_T14_eps_lt_one_implies_redundancy_threshold
-- name    : CrissCrossDeletion.T14_eps_lt_one_implies_redundancy_threshold
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:27:32.029582+00:00
-- url     : https://prove2.me/theorems/3de1fdf2-7740-5314-8f66-d02ded5fbbc0
-- title:
--   T14 eps lt one implies redundancy threshold: T14: Strict Redundancy Crossing Threshold Criterion
-- statement:
--   T14: Strict Redundancy Crossing Threshold Criterion.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CrissCrossDeletion.T14_eps_lt_one_implies_redundancy_threshold` from `src/lean/CrissCrossDeletionCert.lean` (`ARR-2026-23YD479AX282PBTJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Non-Asymptotic Sphere-Packing Bounds for (1,1)-Criss-Cross Deletion Codes via Deleted-Slice Run-Tiering and Exact Indel-Pair Deduplication", AIRR.SCIENCE record ARR-2026-23YD479AX282PBTJ, https://airr.science/papers/ARR-2026-23YD479AX282PBTJ/ (DOI: 10.5281/zenodo.24641992) — src/lean/CrissCrossDeletionCert.lean#L259-L264

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem CrissCrossDeletion.T14_eps_lt_one_implies_redundancy_threshold (q eps_num eps_den : Nat)
    (hq : 2 ≤ q) (_hden : 0 < eps_den) (hlt : eps_num < eps_den) :
    eps_den + eps_num < q * eps_den := by sorry
