-- Prove2me | Theorems.hex_42.hex_71.Thm_GaussianSobolev_mollify_tendsto_of_lipschitz
-- name    : GaussianSobolev.mollify_tendsto_of_lipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:25:06.617929+00:00
-- url     : https://prove2.me/theorems/42714530-5c68-589b-bb19-ef1e2cb7e165
-- title:
--   Gaussian Sobolev: mollify tendsto of lipschitz
-- statement:
--   Mollification of a Lipschitz function converges pointwise as ε → 0.
--
--   This is a direct consequence of the quantitative bound:
--     dist (mollify ε f x) (f x) ≤ L * ∫ ‖z‖ * ρ_ε(z) dz → 0
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/LipschitzMollification.lean#L271-L298
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/LipschitzMollification.lean#L271-L298

import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Topology Convolution
open GaussianSobolev
variable {n : ℕ}

theorem GaussianSobolev.mollify_tendsto_of_lipschitz {f : E n → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (x : E n) :
    Filter.Tendsto (fun ε => mollify ε f x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (f x)) := by sorry
