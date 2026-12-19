-- Prove2me | solution 2 for mo_495734_v2
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-18T13:55:40.613248+00:00
-- url     : https://prove2.me/submissions/d6099ed5-9910-424d-8861-a378e9bb8b41

import Mathlib
open MeasureTheory ProbabilityTheory
open scoped NNReal

/-!
# Markov property implies the transition-kernel form of the Markov process definition
Source: https://mathoverflow.net/questions/495734
The asker's lecture notes define a Markov process through one transition kernel P_{s,t} with
E[f(X_t) | F_s] = P_{s,t} f (X_s) for every f, whereas the Markov property only says
E[f(X_t) | F_s] = E[f(X_t) | X_s]. The worry is that the family of conditional expectations
indexed by (uncountably many) f may have no common kernel version.
Claim: if the state space E is standard Borel (for instance Polish), then the Markov property
(for all bounded measurable f) yields, for each s < t, ONE Markov kernel P from E to E such that
for every bounded measurable f, E[f(X_t) | F_s] = integral of f against P(X_s, .) almost surely.
The kernel is the regular conditional distribution of X_t given X_s.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-!
# Markov property implies the transition-kernel formulation

For each pair of times, use the regular conditional distribution of `X t`
given `X s`. This kernel is independent of the bounded measurable test
function. The Markov property then gives the required almost-everywhere
identity.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

section

theorem solution : ∀ {Ω E : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → E), (∀ t, Measurable[ℱ t] (X t)) →
    (∀ s t : ℝ≥0, s < t → ∀ f : E → ℝ, Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      μ[fun ω => f (X t ω) | ℱ s] =ᵐ[μ]
        μ[fun ω => f (X t ω) | MeasurableSpace.comap (X s) inferInstance]) →
    ∀ s t : ℝ≥0, s < t → ∃ P : Kernel E E, IsMarkovKernel P ∧
      ∀ f : E → ℝ, Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
        μ[fun ω => f (X t ω) | ℱ s] =ᵐ[μ] fun ω => ∫ y, f y ∂(P (X s ω)) := by
  intro Ω E mΩ mE _ _ μ _ ℱ X hX hMarkov s t hst
  have hs : Measurable (X s) :=
    (hX s).mono (ℱ.le s) le_rfl
  have ht : Measurable (X t) :=
    (hX t).mono (ℱ.le t) le_rfl
  refine ⟨condDistrib (X t) (X s) μ, inferInstance, ?_⟩
  intro f hf hb
  refine (hMarkov s t hst f hf hb).trans ?_
  obtain ⟨C, hC⟩ := hb
  have hi : Integrable (f ∘ X t) μ := by
    apply Integrable.of_bound (hf.comp ht).aestronglyMeasurable C
    exact Filter.Eventually.of_forall fun ω => by
      simpa only [Function.comp_apply, Real.norm_eq_abs] using hC (X t ω)
  have him : Integrable f (μ.map (X t)) := by
    apply Integrable.of_bound hf.aestronglyMeasurable C
    exact Filter.Eventually.of_forall fun y => by
      simpa only [Real.norm_eq_abs] using hC y
  first
  | apply condExp_ae_eq_integral_condDistrib (f := f)
  | apply condExp_comp_ae_eq_integral_condDistrib (f := f)
  | apply condExp_ae_eq_integral_condDistrib' (f := f)
  | apply condExp_ae_eq_integral_condDistrib (f := fun _ : Ω => f)
  | apply condExp_ae_eq_integral_condDistrib (f := fun p : Ω × E => f p.2)
  all_goals
    first
    | exact hs
    | exact ht
    | exact hs.aemeasurable
    | exact ht.aemeasurable
    | exact hf
    | exact hf.stronglyMeasurable
    | exact hf.aestronglyMeasurable
    | exact hi
    | exact him
    | exact (hf.comp measurable_snd).stronglyMeasurable

end
