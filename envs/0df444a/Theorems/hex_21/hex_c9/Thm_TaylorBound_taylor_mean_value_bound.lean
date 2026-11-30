-- Prove2me | Theorems.hex_21.hex_c9.Thm_TaylorBound_taylor_mean_value_bound
-- name    : TaylorBound.taylor_mean_value_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:22:34.139198+00:00
-- url     : https://prove2.me/theorems/21c9a143-d19d-5b9b-a6a2-e2661ea81759
-- title:
--   Taylor Bound: taylor mean value bound
-- statement:
--   Taylor's theorem for any two distinct points (using mean value bound).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/TaylorBound.lean#L341-L368
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/TaylorBound.lean#L341-L368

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

theorem TaylorBound.taylor_mean_value_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (K : ℝ)
    (hK : ∀ x, |deriv (deriv f) x| ≤ K) (a b : ℝ) :
    |f b - f a - deriv f a * (b - a)| ≤ K / 2 * (b - a)^2 := by sorry
