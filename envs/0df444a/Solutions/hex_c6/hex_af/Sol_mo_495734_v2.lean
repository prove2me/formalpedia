-- Prove2me | solution 1 for mo_495734_v2
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T13:45:47.058474+00:00
-- url     : https://prove2.me/submissions/ece27b89-28c8-45c7-b1c4-1c3db5b6795d

import Mathlib
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Mo495734

theorem main : ∀ {Ω E : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → E), (∀ t, Measurable[ℱ t] (X t)) →
    (∀ s t : ℝ≥0, s < t → ∀ f : E → ℝ, Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      μ[fun ω => f (X t ω) | ℱ s] =ᵐ[μ]
        μ[fun ω => f (X t ω) | MeasurableSpace.comap (X s) inferInstance]) →
    ∀ s t : ℝ≥0, s < t → ∃ P : Kernel E E, IsMarkovKernel P ∧
      ∀ f : E → ℝ, Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
        μ[fun ω => f (X t ω) | ℱ s] =ᵐ[μ] fun ω => ∫ y, f y ∂(P (X s ω)) := by
  intro Ω E _ _ _ _ μ _ ℱ X hX h s t hst
  have hXs : Measurable (X s) := (hX s).mono (ℱ.le s) le_rfl
  have hXt : Measurable (X t) := (hX t).mono (ℱ.le t) le_rfl
  refine ⟨condDistrib (X t) (X s) μ, inferInstance, ?_⟩
  intro f hf hb
  obtain ⟨C, hC⟩ := hb
  have hint : Integrable (fun a => f (X t a)) μ := by
    refine Integrable.of_bound (hf.comp hXt).aestronglyMeasurable C ?_
    exact Filter.Eventually.of_forall fun x => by simpa using hC (X t x)
  exact (h s t hst f hf ⟨C, hC⟩).trans
    (condExp_ae_eq_integral_condDistrib hXs hXt.aemeasurable hf.stronglyMeasurable hint)

end Mo495734

theorem solution : ∀ {Ω E : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → E), (∀ t, Measurable[ℱ t] (X t)) →
    (∀ s t : ℝ≥0, s < t → ∀ f : E → ℝ, Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      μ[fun ω => f (X t ω) | ℱ s] =ᵐ[μ]
        μ[fun ω => f (X t ω) | MeasurableSpace.comap (X s) inferInstance]) →
    ∀ s t : ℝ≥0, s < t → ∃ P : Kernel E E, IsMarkovKernel P ∧
      ∀ f : E → ℝ, Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
        μ[fun ω => f (X t ω) | ℱ s] =ᵐ[μ] fun ω => ∫ y, f y ∂(P (X s ω)) :=
  fun {_ _ _ _ _ _} μ _ ℱ X hX h s t hst => Mo495734.main μ ℱ X hX h s t hst
