-- Prove2me | Theorems.hex_0c.hex_06.Thm_GaussianPoincare_rescaledDiff_eq_deriv_at_intermediate
-- name    : GaussianPoincare.rescaledDiff_eq_deriv_at_intermediate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:14:40.042908+00:00
-- url     : https://prove2.me/theorems/0c06163d-7c80-5c03-a242-7754f9bc7af0
-- title:
--   Gaussian Poincare: rescaled Diff eq deriv at intermediate
-- statement:
--   The rescaled difference equals f'(ξ) for some ξ between a⁻ and a⁺.
--   This is a consequence of MVT.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L602-L626
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L602-L626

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

theorem GaussianPoincare.rescaledDiff_eq_deriv_at_intermediate {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f)
    (n : ℕ) [NeZero n] (x : RademacherSpace n) :
    ∃ ξ : ℝ, ξ ∈ Set.Ioo (aMinusProd n 0 x) (aPlusProd n 0 x) ∧
      rescaledDiff n f x = deriv f ξ := by sorry
