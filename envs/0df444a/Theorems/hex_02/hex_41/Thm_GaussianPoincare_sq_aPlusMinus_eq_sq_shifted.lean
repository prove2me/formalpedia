-- Prove2me | Theorems.hex_02.hex_41.Thm_GaussianPoincare_sq_aPlusMinus_eq_sq_shifted
-- name    : GaussianPoincare.sq_aPlusMinus_eq_sq_shifted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:16:49.511878+00:00
-- url     : https://prove2.me/theorems/0241eb9a-c6c2-56ee-90ad-3a5245f61408
-- title:
--   Gaussian Poincare: sq a Plus Minus eq sq shifted
-- statement:
--   **Key Identity**: The squared difference (f(a⁺) - f(a⁻))² equals (f(Sₙ) - f(Sₙ - 2εᵢ/√n))² a.s.
--
--   This is because:
--   - When εᵢ = 1: a⁺ = Sₙ, a⁻ = Sₙ - 2/√n = shifted, so the differences are equal.
--   - When εᵢ = -1: a⁺ = Sₙ + 2/√n, a⁻ = Sₙ, shifted = Sₙ + 2/√n.
--     f(a⁺) - f(a⁻) = f(Sₙ + 2/√n) - f(Sₙ)
--     f(Sₙ) - f(shifted) = f(Sₙ) - f(Sₙ + 2/√n) = -(f(a⁺) - f(a⁻))
--     But the squares are equal.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L985-L1002
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L985-L1002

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

theorem GaussianPoincare.sq_aPlusMinus_eq_sq_shifted (n : ℕ) [NeZero n] {f : ℝ → ℝ} (x : RademacherSpace n)
    (hx : x 0 = 1 ∨ x 0 = -1) :
    (f (aPlusProd n 0 x) - f (aMinusProd n 0 x))^2 =
    (f (rademacherSumProd n x) - f (rademacherSumShifted n 0 x))^2 := by sorry
