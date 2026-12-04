-- Prove2me | Theorems.hex_0e.hex_19.Thm_Kyprianou_Ch07_weightedCosineDifferencesEventuallyUniformlyBoundedV1
-- name    : Kyprianou.Ch07.weightedCosineDifferencesEventuallyUniformlyBoundedV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:36:28.760449+00:00
-- url     : https://prove2.me/theorems/0e19bd79-27c3-5ad6-8388-df9c7aae9ae8
-- title:
--   Integrable real boundary spectrum bounds all limiting cosine differences
-- statement:
--   For a continuous nonnegative integrable spectral density, an integrable weighted boundary real reciprocal gives the same eventual upper bound for every cosine-compensated Abel integral, as the discounts approach one.
-- source:
--   Kyprianou (2006), Theorem 7.4; Port–Stone compact-test potential proof.

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open Filter Set MeasureTheory
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.weightedCosineDifferencesEventuallyUniformlyBoundedV1
    (M : Measure ℝ) [IsProbabilityMeasure M] (g : ℝ → ℝ) (hg : Continuous g) (hIg : Integrable g)
    (hg0 : ∀ θ, 0 ≤ g θ)
    (ρ c q : ℝ) (hρ : 0 < ρ) (hc : 0 < c) (hq0 : 0 ≤ q) (hq : q < 1)
    (hNear : ∀ θ, |θ| < ρ → c*θ^2 ≤ 1-(charFun M θ).re)
    (hFar : ∀ θ, ρ ≤ |θ| → ‖charFun M θ‖ ≤ q)
    (hB : Integrable (fun θ => g θ*((1-charFun M θ)⁻¹).re))
    (r : ℕ → ℝ) (hr : ∀ n, 1/2 ≤ r n ∧ r n < 1) (hrt : Tendsto r atTop (𝓝 1)) :
    ∃ C : ℝ, ∀ y : ℝ, ∀ᶠ n : ℕ in atTop,
      (∫ θ, g θ * (1-Real.cos (θ*y))*((1-(r n:ℂ)*charFun M θ)⁻¹).re) ≤ C := by
  sorry
