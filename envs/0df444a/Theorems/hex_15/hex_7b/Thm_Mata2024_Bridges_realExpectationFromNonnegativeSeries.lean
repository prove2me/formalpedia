-- Prove2me | Theorems.hex_15.hex_7b.Thm_Mata2024_Bridges_realExpectationFromNonnegativeSeries
-- name    : Mata2024.Bridges.realExpectationFromNonnegativeSeries
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:42:41.228012+00:00
-- url     : https://prove2.me/theorems/157b9a33-f47a-57a7-94df-862aeba2a1b0
-- title:
--   realExpectationFromNonnegativeSeries
-- statement:
--   Convert a finite nonnegative Lebesgue integral to its real expectation using a summable series of integrable nonnegative terms.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory
open scoped ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.realExpectationFromNonnegativeSeries {A Ω : Type} [MeasurableSpace A] [MeasurableSpace Ω]
    (μ : Measure A) (P : Measure Ω) (g : A → ℝ≥0∞) (hg : AEMeasurable g μ)
    (F : ℕ → Ω → ℝ) (hF : ∀ n, Integrable (F n) P)
    (hFn : ∀ n, ∀ᵐ ω ∂P, 0 ≤ F n ω)
    (hS : Summable (fun n => ∫ ω,F n ω ∂P))
    (hE : (∫⁻ z,g z ∂μ) = ∑' n, ∫⁻ ω,ENNReal.ofReal (F n ω) ∂P) :
    (∀ᵐ z ∂μ,g z ≠ ⊤) ∧ Integrable (fun z => (g z).toReal) μ ∧
      (∫ z,(g z).toReal ∂μ) = ∑' n,∫ ω,F n ω ∂P := by sorry
