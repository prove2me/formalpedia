-- Prove2me | Theorems.hex_28.hex_dd.Thm_NDLEnergy_metric_weighted_pair_bound
-- name    : NDLEnergy.metric_weighted_pair_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:55:16.462043+00:00
-- url     : https://prove2.me/theorems/28dd25f1-b49d-539c-9a9b-0a9d5044b2e0
-- title:
--   Metric weighted pair bound: Theorem 2 (Weighted Metric Pair Bound):
-- statement:
--   Theorem 2 (Weighted Metric Pair Bound):
--   If `n * d <= t_u + t_v` and `d >= 0`, `w >= 0` (where `w = M^2 / (t_u * t_v)` in cleared
--   denominators), then `n * (d^2 * w) <= (t_u * d + t_v * d) * w`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NDLEnergy.metric_weighted_pair_bound` from `src/lean/NormalizedDistanceLaplacianEnergyCore.lean` (`ARR-2026-76AJ4D0BCG9N4TBM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Universal Metric and Kantorovich Energy Laws for the Normalized Distance Laplacian and Symplectic Polar Extremizers", AIRR.SCIENCE record ARR-2026-76AJ4D0BCG9N4TBM, https://airr.science/papers/ARR-2026-76AJ4D0BCG9N4TBM/ (DOI: 10.5281/zenodo.24731596) â€” src/lean/NormalizedDistanceLaplacianEnergyCore.lean#L121-L136

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM

open NDLEnergy

theorem NDLEnergy.metric_weighted_pair_bound (n d tu tv w : Int)
    (hd : 0 ≤ d) (hw : 0 ≤ w) (hsum : n * d ≤ tu + tv) :
    n * (d * d * w) ≤ (tu * d + tv * d) * w := by sorry
