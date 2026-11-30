-- Prove2me | Theorems.hex_16.hex_f1.Thm_GaussianPoincare_taylor_bound_on_law
-- name    : GaussianPoincare.taylor_bound_on_law
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:16:27.51713+00:00
-- url     : https://prove2.me/theorems/16f13ef8-507e-5129-a8bb-0b48327af980
-- title:
--   Gaussian Poincare: taylor bound on law
-- statement:
--   The Taylor bound expressed in terms of the law of Sₙ.
--   This uses the change of variables formula: ∫ g(Sₙ) dμₙ = ∫ g d(μₙ.map Sₙ).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L418-L472
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L418-L472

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

theorem GaussianPoincare.taylor_bound_on_law {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) (n : ℕ) :
    ∫ x, (f x)^2 ∂(rademacherLaw (n + 1)).toMeasure -
      (∫ x, f x ∂(rademacherLaw (n + 1)).toMeasure)^2 ≤
    ∫ x, (deriv f x)^2 ∂(rademacherLaw (n + 1)).toMeasure +
    4 * secondDerivBound f hf / Real.sqrt (n + 1 : ℝ) *
      ∫ x, |deriv f x| ∂(rademacherLaw (n + 1)).toMeasure +
    4 * (secondDerivBound f hf)^2 / (n + 1 : ℝ) := by sorry
