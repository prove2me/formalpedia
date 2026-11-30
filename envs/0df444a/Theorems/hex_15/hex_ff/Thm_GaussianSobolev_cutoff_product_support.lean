-- Prove2me | Theorems.hex_15.hex_ff.Thm_GaussianSobolev_cutoff_product_support
-- name    : GaussianSobolev.cutoff_product_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:15:04.613325+00:00
-- url     : https://prove2.me/theorems/15ff1850-d24e-5eb8-9b63-dc06be66a1cc
-- title:
--   Gaussian Sobolev: cutoff product support
-- statement:
--   Helper: The support of f * smoothCutoffR R is contained in the closed ball of radius 2R.
--       This follows from the compact support of smoothCutoffR.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L967-L972
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L967-L972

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

theorem GaussianSobolev.cutoff_product_support {f : E n → ℝ} {R : ℝ} (hR : 0 < R) :
    tsupport (f * smoothCutoffR R) ⊆ Metric.closedBall 0 (2 * R) := by sorry
