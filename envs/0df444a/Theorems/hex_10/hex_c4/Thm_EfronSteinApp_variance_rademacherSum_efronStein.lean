-- Prove2me | Theorems.hex_10.hex_c4.Thm_EfronSteinApp_variance_rademacherSum_efronStein
-- name    : EfronSteinApp.variance_rademacherSum_efronStein
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:01:28.532936+00:00
-- url     : https://prove2.me/theorems/10c48f8e-16a7-585c-87e0-076b5de45406
-- title:
--   Efron Stein App: variance rademacher Sum efron Stein
-- statement:
--   **Part 2 Main Theorem**: Variance bound for f(S_n) using Efron-Stein.
--
--   For `f ∈ C_c²(ℝ)` and the normalized Rademacher sum `S_n`:
--     `Var(f(S_n)) ≤ (n/4) * E[(f(S_n + (1-ε₁)/√n) - f(S_n - (1+ε₁)/√n))²]`
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L424-L652
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L424-L652

import Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Normed.Group.Bounded
import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology
open EfronSteinApp
open RademacherApprox
variable (n : ℕ)
variable [NeZero n]

theorem EfronSteinApp.variance_rademacherSum_efronStein (f : ℝ → ℝ) (hf : CompactlySupportedSmooth f) :
    variance (fun x : RademacherSpace n => f (rademacherSumProd n x)) (rademacherProductMeasure n) ≤
    (n : ℝ) / 4 * ∫ x, (f (aPlusProd n 0 x) - f (aMinusProd n 0 x))^2 ∂(rademacherProductMeasure n) := by sorry
