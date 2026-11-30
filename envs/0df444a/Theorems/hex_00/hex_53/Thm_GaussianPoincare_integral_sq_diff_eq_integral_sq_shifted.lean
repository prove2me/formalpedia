-- Prove2me | Theorems.hex_00.hex_53.Thm_GaussianPoincare_integral_sq_diff_eq_integral_sq_shifted
-- name    : GaussianPoincare.integral_sq_diff_eq_integral_sq_shifted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:16:50.875789+00:00
-- url     : https://prove2.me/theorems/0053fa85-e510-5116-9386-ff435d0d14ed
-- title:
--   Gaussian Poincare: integral sq diff eq integral sq shifted
-- statement:
--   The integral of the squared difference using aPlusProd/aMinusProd equals
--   the integral using rademacherSumProd/rademacherSumShifted.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L1014-L1019
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L1014-L1019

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

theorem GaussianPoincare.integral_sq_diff_eq_integral_sq_shifted (n : ℕ) [NeZero n] (f : ℝ → ℝ) :
    ∫ x, (f (aPlusProd n 0 x) - f (aMinusProd n 0 x))^2 ∂(rademacherProductMeasure n) =
    ∫ x, (f (rademacherSumProd n x) - f (rademacherSumShifted n 0 x))^2
      ∂(rademacherProductMeasure n) := by sorry
