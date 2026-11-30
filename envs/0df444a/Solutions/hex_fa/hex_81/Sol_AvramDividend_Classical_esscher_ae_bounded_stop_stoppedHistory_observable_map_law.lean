-- Prove2me | solution 1 for AvramDividend.Classical.esscher_ae_bounded_stop_stoppedHistory_observable_map_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-29T00:47:00.089597+00:00
-- url     : https://prove2.me/submissions/869fc892-26e8-487f-a3be-4071f96db46c

import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Theorems.hex_2a.hex_e8.Thm_AvramDividend_Classical_esscher_ae_bounded_stop_stoppedHistory_density_eq
import Mathlib.Analysis.Complex.Exponential

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open AvramDividend.Classical MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (θ : ℝ) (hθ : 0 ≤ θ)
    (τ : Ω → ℝ≥0)
    (hstop : IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0)))
    (H : ℝ≥0) (haeBound : ∀ᵐ ω ∂P, τ ω ≤ H)
    (T : ℝ≥0) (hT : H + 1 ≤ T)
    {β : Type*} [MeasurableSpace β] (Y : Ω → β)
    (hY : Measurable Y)
    (hYstopped : ∀ (B : Set β), MeasurableSet B →
      ∀ s : ℝ≥0, MeasurableSet[𝓕 s]
        ((Y ⁻¹' B) ∩ {ω : Ω | τ ω ≤ s})) :
    Measure.map Y
      (P.withDensity (fun ω => ENNReal.ofReal
        (Real.exp (θ * X.X T ω - (T : ℝ) * X.ψ θ)))) =
    Measure.map Y
      (P.withDensity (fun ω => ENNReal.ofReal
        (Real.exp (θ * X.X (τ ω) ω -
          (τ ω : ℝ) * X.ψ θ)))) := by
  apply Measure.ext
  intro B hB
  rw [Measure.map_apply hY hB, Measure.map_apply hY hB]
  exact esscher_ae_bounded_stop_stoppedHistory_density_eq
    X θ hθ τ hstop H haeBound T hT (Y ⁻¹' B)
      (hYstopped B hB)
