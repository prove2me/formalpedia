-- Prove2me | Theorems.hex_33.hex_6b.Thm_GaussianPoincare_tendsto_n_times_sq_diff
-- name    : GaussianPoincare.tendsto_n_times_sq_diff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:16:42.095396+00:00
-- url     : https://prove2.me/theorems/336bf5c4-b246-57b8-bf65-3bd78fd2b7b1
-- title:
--   Gaussian Poincare: tendsto n times sq diff
-- statement:
--   **Main Intermediate Result (n times single term version)**:
--
--   For f ∈ C_c²(ℝ), as n → ∞:
--     n · E[(f(a⁺₀) - f(a⁻₀))²] → 4 · E[f'(X)²]
--
--   This is equivalent to the sum version by symmetry of Rademacher variables.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L840-L881
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L840-L881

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

theorem GaussianPoincare.tendsto_n_times_sq_diff {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    Tendsto (fun n : ℕ => (↑(n + 1) : ℝ) *
        ∫ x, (f (aPlusProd (n + 1) 0 x) - f (aMinusProd (n + 1) 0 x))^2
          ∂rademacherProductMeasure (n + 1))
    atTop (𝓝 (4 * ∫ x, (deriv f x)^2 ∂stdGaussianMeasure)) := by sorry
