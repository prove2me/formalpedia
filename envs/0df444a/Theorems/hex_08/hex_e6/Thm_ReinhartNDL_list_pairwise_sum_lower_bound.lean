-- Prove2me | Theorems.hex_08.hex_e6.Thm_ReinhartNDL_list_pairwise_sum_lower_bound
-- name    : ReinhartNDL.list_pairwise_sum_lower_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:37:01.97445+00:00
-- url     : https://prove2.me/theorems/08e699c5-1e1b-53fb-9ecd-243b18b85729
-- title:
--   List pairwise sum lower bound: Theorem 5: Nonnegativity of 2 * sum_{i < j} y_i y_j + sum_i y_i^2 = (sum_i y_i)^2 >= 0
-- statement:
--   Theorem 5: Nonnegativity of 2 * sum_{i < j} y_i y_j + sum_i y_i^2 = (sum_i y_i)^2 >= 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ReinhartNDL.list_pairwise_sum_lower_bound` from `src/lean/ReinhartNormalizedDistanceLaplacianCore.lean` (`ARR-2026-0XPTDFT8VJ8JDTRK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact Universal Constant 4/sqrt(3) for Reinhart's Normalized Distance Laplacian Conjecture, Sharp Aspect-Ratio Bounds, and Quantitative KPK Stability", AIRR.SCIENCE record ARR-2026-0XPTDFT8VJ8JDTRK, https://airr.science/papers/ARR-2026-0XPTDFT8VJ8JDTRK/ (DOI: 10.5281/zenodo.24731540) — src/lean/ReinhartNormalizedDistanceLaplacianCore.lean#L153-L158

import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK

open ReinhartNDL

theorem ReinhartNDL.list_pairwise_sum_lower_bound (ys : List Int) :
    -(listSqSum ys) ≤ 2 * pairwiseProdSum ys := by sorry
