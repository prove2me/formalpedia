-- Prove2me | Theorems.hex_3e.hex_c4.Thm_DistanceKemeny_negative_type_deficit_nonneg_and_stability
-- name    : DistanceKemeny.negative_type_deficit_nonneg_and_stability
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:08:33.003847+00:00
-- url     : https://prove2.me/theorems/3ec48f3d-4799-5415-8df3-284c72db7864
-- title:
--   Negative type deficit nonneg and stability: Theorem 4 (Negative-Type Deficit Nonnegativity & Stability Factor 1/4):
-- statement:
--   Theorem 4 (Negative-Type Deficit Nonnegativity & Stability Factor 1/4):
--   When `M <= d <= 2 * M`, `(d - M) * (2 * M - d) >= 0` and
--   `d * ((d - M) * (2 * M - d)) <= 2 * M * ((d - M) * (2 * M - d))`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceKemeny.negative_type_deficit_nonneg_and_stability` from `src/lean/DistanceKemenyConstantCore.lean` (`ARR-2026-4G3B4T37278HWTCX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Constant-Window Collapse of Kemeny's Constant for Distance Random Walks on Finite Metric Spaces and Graphs", AIRR.SCIENCE record ARR-2026-4G3B4T37278HWTCX, https://airr.science/papers/ARR-2026-4G3B4T37278HWTCX/ (DOI: 10.5281/zenodo.24731626) â€” src/lean/DistanceKemenyConstantCore.lean#L92-L108

import Definitions.hex_1f.hex_35.Def_DistanceKemenyConstantCore_8HWTCX

open DistanceKemeny

theorem DistanceKemeny.negative_type_deficit_nonneg_and_stability (d M : Int)
    (hlo : M ≤ d) (hhi : d ≤ 2 * M) :
    0 ≤ (d - M) * (2 * M - d) ∧
    d * ((d - M) * (2 * M - d)) ≤ 2 * M * ((d - M) * (2 * M - d)) := by sorry
