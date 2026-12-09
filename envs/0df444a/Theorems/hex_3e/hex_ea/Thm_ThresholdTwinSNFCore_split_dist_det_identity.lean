-- Prove2me | Theorems.hex_3e.hex_ea.Thm_ThresholdTwinSNFCore_split_dist_det_identity
-- name    : ThresholdTwinSNFCore.split_dist_det_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:38:47.903528+00:00
-- url     : https://prove2.me/theorems/3eea747b-5cdc-5122-9cce-2acc668c023f
-- title:
--   Split dist det identity: 11. Complete split Distance factor identity: 2*(a-1)*(b-1) - a*b = (a-2)*(b-2) - 2
-- statement:
--   11. Complete split Distance factor identity: 2*(a-1)*(b-1) - a*b = (a-2)*(b-2) - 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ThresholdTwinSNFCore.split_dist_det_identity` from `src/lean/ThresholdTwinSNFCore.lean` (`ARR-2026-2H0G6RG2DR8KBTMY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Threshold Graphs and Modular Blowups Across Adjacency, Seidel, Distance, and Laplacian Matrices", AIRR.SCIENCE record ARR-2026-2H0G6RG2DR8KBTMY, https://airr.science/papers/ARR-2026-2H0G6RG2DR8KBTMY/ â€” src/lean/ThresholdTwinSNFCore.lean#L85-L96

import Definitions.hex_bf.hex_9e.Def_ThresholdTwinSNFCore_8KBTMY

open ThresholdTwinSNFCore

theorem ThresholdTwinSNFCore.split_dist_det_identity (a b : Int) :
    2 * (a - 1) * (b - 1) - a * b = (a - 2) * (b - 2) - 2 := by sorry
