-- Prove2me | Theorems.hex_20.hex_22.Thm_komlos_reciprocal_cauchy_subsequence
-- name    : komlos_reciprocal_cauchy_subsequence
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T08:55:29.524386+00:00
-- url     : https://prove2.me/theorems/202277b0-015d-5783-b401-43ae04431fbc
-- title:
--   Mean-square reciprocal Cauchy sequences have an almost surely convergent subsequence
-- statement:
--   For measurable extended-nonnegative random variables, the mean-square Cauchy property of their compactified reciprocal coordinates yields a subsequence, with indices at least their positions, converging almost surely to a measurable extended-nonnegative limit. Use L2 completeness and almost sure subsequence extraction, then the continuous inverse compactification.
-- source:
--   Source-faithful decomposition of komlos_ennreal; L2 completeness and subsequence convergence.

import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.ENNReal.Action
import Mathlib.Analysis.Convex.Hull
open MeasureTheory Filter
open scoped ENNReal NNReal Topology

theorem komlos_reciprocal_cauchy_subsequence {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (Y : ℕ → Ω → ℝ≥0∞) (hY : ∀ n, Measurable (Y n))
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n m, N ≤ n → N ≤ m →
      (∫ ω, (((1 + Y n ω)⁻¹ : ℝ≥0∞).toReal -
        ((1 + Y m ω)⁻¹ : ℝ≥0∞).toReal)^2 ∂P) < ε) :
    ∃ (u : ℕ → ℕ) (L : Ω → ℝ≥0∞), (∀ n, n ≤ u n) ∧ Measurable L ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => Y (u n) ω) atTop (𝓝 (L ω)) := by sorry
