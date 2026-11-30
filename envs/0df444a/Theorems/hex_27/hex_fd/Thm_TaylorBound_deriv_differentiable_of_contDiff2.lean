-- Prove2me | Theorems.hex_27.hex_fd.Thm_TaylorBound_deriv_differentiable_of_contDiff2
-- name    : TaylorBound.deriv_differentiable_of_contDiff2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:02:06.607804+00:00
-- url     : https://prove2.me/theorems/27fdb15e-04d2-53f5-949a-9bd4c825d79b
-- title:
--   Taylor Bound: deriv differentiable of cont Diff2
-- statement:
--   The derivative of a C² function is differentiable.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/TaylorBound.lean#L236-L239
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/TaylorBound.lean#L236-L239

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

theorem TaylorBound.deriv_differentiable_of_contDiff2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (deriv f) := by sorry
