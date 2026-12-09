-- Prove2me | Theorems.hex_2d.hex_19.Thm_NDLEnergy_metric_triangle_step_nonneg
-- name    : NDLEnergy.metric_triangle_step_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:55:07.28976+00:00
-- url     : https://prove2.me/theorems/2d199e8f-e56e-5690-9665-c1b3a1ffbcaf
-- title:
--   Metric triangle step nonneg: Theorem 1 (Pointwise Metric Triangle-Deficit Identity & Nonnegativity):
-- statement:
--   Theorem 1 (Pointwise Metric Triangle-Deficit Identity & Nonnegativity):
--   For every triple of distances satisfying `d_uv >= 0` and `d_uw + d_wv >= d_uv`,
--   the exact triple-sum summand `d_uv * (d_uw + d_wv - d_uv)` equals
--   `d_uv * d_uw + d_uv * d_wv - d_uv^2` and is nonnegative.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NDLEnergy.metric_triangle_step_nonneg` from `src/lean/NormalizedDistanceLaplacianEnergyCore.lean` (`ARR-2026-76AJ4D0BCG9N4TBM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Universal Metric and Kantorovich Energy Laws for the Normalized Distance Laplacian and Symplectic Polar Extremizers", AIRR.SCIENCE record ARR-2026-76AJ4D0BCG9N4TBM, https://airr.science/papers/ARR-2026-76AJ4D0BCG9N4TBM/ (DOI: 10.5281/zenodo.24731596) â€” src/lean/NormalizedDistanceLaplacianEnergyCore.lean#L106-L119

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM

open NDLEnergy

theorem NDLEnergy.metric_triangle_step_nonneg (duv duw dwv : Int)
    (hpos : 0 ≤ duv) (htri : duv ≤ duw + dwv) :
    0 ≤ duv * (duw + dwv - duv) ∧
      duv * (duw + dwv - duv) = duv * duw + duv * dwv - duv * duv := by sorry
