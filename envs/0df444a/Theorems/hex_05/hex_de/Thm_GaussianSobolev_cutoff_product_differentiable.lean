-- Prove2me | Theorems.hex_05.hex_de.Thm_GaussianSobolev_cutoff_product_differentiable
-- name    : GaussianSobolev.cutoff_product_differentiable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:15:03.161192+00:00
-- url     : https://prove2.me/theorems/05de799f-97c4-5e6d-a9cb-67d60d57f609
-- title:
--   Gaussian Sobolev: cutoff product differentiable
-- statement:
--   Helper: f * smoothCutoffR R is differentiable if f is differentiable.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L982-L985
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L982-L985

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology Convolution Pointwise
open GaussianSobolev
variable {n : ℕ}

theorem GaussianSobolev.cutoff_product_differentiable {f : E n → ℝ} {R : ℝ} (hR : 0 < R)
    (hf_diff : Differentiable ℝ f) : Differentiable ℝ (f * smoothCutoffR R) := by sorry
