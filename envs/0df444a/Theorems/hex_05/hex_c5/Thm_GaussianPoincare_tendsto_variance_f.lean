-- Prove2me | Theorems.hex_05.hex_c5.Thm_GaussianPoincare_tendsto_variance_f
-- name    : GaussianPoincare.tendsto_variance_f
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:16:18.399166+00:00
-- url     : https://prove2.me/theorems/05c53761-80ce-54a2-be82-4f3503ea03a6
-- title:
--   Gaussian Poincare: tendsto variance f
-- statement:
--   The variance of f under the law of Sₙ converges to the variance under Gaussian.
--   Variance = E[f²] - (E[f])², and both terms converge.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L377-L383
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L377-L383

import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
open GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound

theorem GaussianPoincare.tendsto_variance_f {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    Tendsto (fun n => ∫ x, (f x)^2 ∂(rademacherLaw (n + 1)).toMeasure -
                      (∫ x, f x ∂(rademacherLaw (n + 1)).toMeasure)^2) atTop
      (𝓝 (∫ x, (f x)^2 ∂stdGaussianMeasure - (∫ x, f x ∂stdGaussianMeasure)^2)) := by sorry
