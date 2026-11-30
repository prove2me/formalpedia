-- Prove2me | Theorems.hex_22.hex_a1.Thm_GaussianSobolev_smoothCutoffR_fderiv_bound
-- name    : GaussianSobolev.smoothCutoffR_fderiv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:32:51.171201+00:00
-- url     : https://prove2.me/theorems/22a15c84-f98b-5625-a271-728811d70f4c
-- title:
--   Gaussian Sobolev: smooth Cutoff R fderiv bound
-- statement:
--   The gradient of smoothCutoffR has norm bounded by C/R.
--       Proof sketch: χ_R(x) = χ(‖x‖/R), so by chain rule
--       ∇χ_R(x) = χ'(‖x‖/R) · ∇(‖·‖/R)(x), and ‖∇(‖·‖/R)‖ ≤ 1/R.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Cutoff.lean#L99-L167
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Cutoff.lean#L99-L167

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}

theorem GaussianSobolev.smoothCutoffR_fderiv_bound {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E n, ‖fderiv ℝ (smoothCutoffR R) x‖ ≤ C / R := by sorry
