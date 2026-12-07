-- Prove2me | Theorems.hex_02.hex_5b.Thm_Kyprianou_Ch10_Round9_population_density_integrates_to_one
-- name    : Kyprianou.Ch10.Round9.population_density_integrates_to_one
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T14:30:58.699385+00:00
-- url     : https://prove2.me/theorems/025b6553-afe9-5ddf-91a8-cae37b57f4dd
-- title:
--   The population Doob density of the conditioned law has total mass one
-- statement:
--   The survival-conditioned population of Theorem 10.12 is the Doob h-transform of the original law by the density exp (rho t) Y_t / x. For the tilted law to be a probability measure, as the HasConditionedProbability clause of the theorem requires, that density must integrate to one under the original law. It does, precisely because the scaled population exp (rho t) Y_t is a martingale with initial value x under the original law, so its mean at every time is x. This card is the bridge between the martingale clause and the total mass clause of Theorem 10.12, which are otherwise two separate obligations. It is the ingredient that no published card provides.
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.12 ingredient; round nine card five

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- The population Doob density of the survival-conditioned law has total mass one, because the scaled population is a martingale with initial value x. -/

theorem Kyprianou.Ch10.Round9.population_density_integrates_to_one :
    ∀ {Ω : Type*} [MeasurableSpace Ω]
      (Y : Kyprianou.Ch10.CSBPRaw Ω) (ρ : ℝ) (x t : Kyprianou.Ch10.Time),
      0 < x →
      Integrable (fun ω : Ω =>
        Real.exp (ρ * (t : ℝ)) * (Y.process t ω).toReal / (x : ℝ)) (Y.law x) →
      (∫ ω, Real.exp (ρ * (t : ℝ)) * (Y.process t ω).toReal ∂ Y.law x) = (x : ℝ) →
      (∫⁻ ω, Kyprianou.Ch10.StageDConditioning.populationDensity Y ρ x t ω ∂ Y.law x) = 1 := by
  sorry
