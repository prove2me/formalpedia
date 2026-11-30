-- Prove2me | Theorems.hex_0f.hex_ee.Thm_GaussianSobolev_cutoff_product_contDiff_one
-- name    : GaussianSobolev.cutoff_product_contDiff_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:34:50.125532+00:00
-- url     : https://prove2.me/theorems/0fee5944-a465-50ae-8ec3-800b42b735a6
-- title:
--   Gaussian Sobolev: cutoff product cont Diff one
-- statement:
--   Helper: f * smoothCutoffR R is C¹ if f is differentiable with continuous gradient.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L1011-L1017
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L1011-L1017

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

theorem GaussianSobolev.cutoff_product_contDiff_one {f : E n → ℝ} {R : ℝ} (hR : 0 < R)
    (hf_diff : Differentiable ℝ f)
    (hf_grad_cont : Continuous (fun x => fderiv ℝ f x)) :
    ContDiff ℝ 1 (f * smoothCutoffR R) := by sorry
