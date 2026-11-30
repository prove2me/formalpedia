-- Prove2me | Theorems.hex_01.hex_cc.Thm_chernoff_bound_subGaussian
-- name    : chernoff_bound_subGaussian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:50:47.484188+00:00
-- url     : https://prove2.me/theorems/01cc6538-de49-5aad-a7b9-8a34a49b1e96
-- title:
--   chernoff bound sub Gaussian: chernoff bound sub Gaussian
-- statement:
--   Chernoff bound optimized for sub-Gaussian random variables.
--       If cgf(X, t) ≤ t²σ²/2, then P(X ≥ u) ≤ exp(-u²/(2σ²)).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MeasureInfrastructure.lean#L43-L63
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MeasureInfrastructure.lean#L43-L63

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
set_option autoImplicit false
open MeasureTheory Set Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

theorem chernoff_bound_subGaussian {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {σ u : ℝ} (hσ : 0 < σ) (hu : 0 < u)
    (h_sgb : ∀ t : ℝ, ProbabilityTheory.cgf X μ t ≤ t^2 * σ^2 / 2)
    (h_int : ∀ t : ℝ, Integrable (fun ω => exp (t * X ω)) μ) :
    (μ {ω | u ≤ X ω}).toReal ≤ exp (-u^2 / (2 * σ^2)) := by sorry
