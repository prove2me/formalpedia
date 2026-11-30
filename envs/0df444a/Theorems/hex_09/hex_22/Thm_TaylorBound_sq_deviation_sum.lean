-- Prove2me | Theorems.hex_09.hex_22.Thm_TaylorBound_sq_deviation_sum
-- name    : TaylorBound.sq_deviation_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:02:21.335604+00:00
-- url     : https://prove2.me/theorems/0922130e-8192-5f06-b363-1d4dce2a27ac
-- title:
--   Taylor Bound: sq deviation sum
-- statement:
--   For a Rademacher variable (taking values ±1), the sum of squared deviations
--       `(a⁺ - Sₙ)² + (a⁻ - Sₙ)² = 4/n`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/TaylorBound.lean#L49-L68
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/TaylorBound.lean#L49-L68

import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function
open scoped ENNReal Topology
open TaylorBound
open EfronSteinApp RademacherApprox
variable (n : ℕ) [NeZero n]

theorem TaylorBound.sq_deviation_sum (x : RademacherSpace n) (hx : x 0 = 1 ∨ x 0 = -1) :
    (aPlusProd n 0 x - rademacherSumProd n x)^2 +
    (aMinusProd n 0 x - rademacherSumProd n x)^2 = 4 / n := by sorry
