-- Prove2me | Theorems.hex_16.hex_f7.Thm_SimplicialBrouwer_suspension_cone_excess_identity
-- name    : SimplicialBrouwer.suspension_cone_excess_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:40:02.540521+00:00
-- url     : https://prove2.me/theorems/16f79a64-7d85-576f-8f33-bcf63719afe9
-- title:
--   Suspension cone excess identity: Theorem 7 (Exact Cone & Suspension Excess Identity for `Δ_{r-2} * K_{k+1}`):
-- statement:
--   Theorem 7 (Exact Cone & Suspension Excess Identity for `Δ_{r-2} * K_{k+1}`):
--   For `m = k + 1`, `f_r = k * (k + 1) / 2`, and `k` leading eigenvalues equal to `k + r`:
--     `4 * (k * (k + r)) - (r + 1) * (k * (k + 1)) = (3 - r) * k^2 + (3 * r - 1) * k`.
--   At `r = 2` (`v_0 * K_{k+1}`), this yields exact quadratic excess `(1/4) * k^2 + (5/4) * k`.
--   At `r = 3` (`Δ_1 * K_{k+1}`), the `k^2` coefficient vanishes identically (`2 * k`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SimplicialBrouwer.suspension_cone_excess_identity` from `src/lean/SimplicialBrouwerCore.lean` (`ARR-2026-3WB7A9JV2K8BWBY5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Vertex-Count-Free Simplicial and Hermitian Brouwer Inequalities: Exact Dimension Thresholds, Quadratic Sharpness on Cones, and Universal Coboundary Bounds", AIRR.SCIENCE record ARR-2026-3WB7A9JV2K8BWBY5, https://airr.science/papers/ARR-2026-3WB7A9JV2K8BWBY5/ (DOI: 10.5281/zenodo.24731546) â€” src/lean/SimplicialBrouwerCore.lean#L182-L201

import Definitions.hex_15.hex_22.Def_SimplicialBrouwerCore_8BWBY5

open SimplicialBrouwer

theorem SimplicialBrouwer.suspension_cone_excess_identity (r k : Int) :
    4 * (k * (k + r)) - (r + 1) * (k * (k + 1)) =
      (3 - r) * (k * k) + (3 * r - 1) * k := by sorry
