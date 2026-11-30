-- Prove2me | Theorems.hex_1d.hex_2d.Thm_GaussianSobolev_smoothCutoff_deriv_bounded
-- name    : GaussianSobolev.smoothCutoff_deriv_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:11:20.499342+00:00
-- url     : https://prove2.me/theorems/1d2df32a-1f87-54bf-b0f0-91dc9581bcdf
-- title:
--   Gaussian Sobolev: smooth Cutoff deriv bounded
-- statement:
--   The derivative of smoothCutoff is bounded.
--       This follows from smoothCutoff being smooth with compact support.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Cutoff.lean#L33-L77
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Cutoff.lean#L33-L77

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}

theorem GaussianSobolev.smoothCutoff_deriv_bounded :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ‖deriv smoothCutoff x‖ ≤ C := by sorry
