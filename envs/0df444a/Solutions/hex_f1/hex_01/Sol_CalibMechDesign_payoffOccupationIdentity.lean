-- Prove2me | solution 1 for CalibMechDesign.payoffOccupationIdentity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:21:41.462493+00:00
-- url     : https://prove2.me/submissions/f66ac569-d740-4b7b-83ce-c5c69dc1c405

import Definitions.hex_13.hex_a5.Def_CalibMechDesign_Dynamic

open CalibMechDesign MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

private theorem playProb {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (φ : DynMech S M A) (hφ : φ.IsMarkov) (st : AgentStrategy Θ M A) (hs : st.IsValid)
    (T : ℕ) : IsProbabilityMeasure (playLaw ρ f a0 φ st T) := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  have step (t) (x : S × (Fin t → Rec Θ M A)) : IsProbabilityMeasure (stepLaw f a0 φ st t x) := by
    have : IsMarkovKernel (φ.κ t) := hφ t
    have : IsMarkovKernel (st.σ t) := (hs t).2.2
    constructor
    unfold stepLaw
    simp only [Measure.finsetSum_apply, Measure.smul_apply, Measure.add_apply,smul_eq_mul,
      Measure.bind_apply MeasurableSet.univ (Measurable.of_discrete.aemeasurable),
      Measure.map_apply Measurable.of_discrete MeasurableSet.univ,Set.preimage_univ,
      measure_univ,lintegral_one,mul_one]
    convert hf.2 ▸ (ENNReal.ofReal_sum_of_nonneg (s := univ) (fun i _ => hf.1 i)).symm using 1
    all_goals try simp
    apply sum_congr rfl; intro θ _
    rw [← ENNReal.ofReal_add ((hs t).2.1 _).1 (sub_nonneg.mpr ((hs t).2.1 _).2)]
    simp
  induction T with
  | zero => exact Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable
  | succ t ih =>
    constructor
    rw [playLaw,Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]
    simp [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, measure_univ]

theorem solution {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (u : A → Θ → S → ℝ) (φ : DynMech S M A) (hφ : φ.IsMarkov)
    (st : AgentStrategy Θ M A) (hs : st.IsValid) (T : ℕ) :
    avgPayoff ρ f a0 u φ st T =
      ∑ s, ∑ θ, ∑ a, occupation ρ f a0 φ st T a θ s * u a θ s := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  let P := playLaw ρ f a0 φ st T
  have : IsProbabilityMeasure P := playProb _ _ hf _ _ hφ _ hs _
  let pick (t : Fin T) (x : S × (Fin T → Rec Θ M A)) : S × Θ × A := (x.1,(x.2 t).1,(x.2 t).2.2)
  let val (y : S × Θ × A) := u y.2.2 y.2.1 y.1
  have pe (t : Fin T) : (∫ x, val (pick t x) ∂P) =
      ∑ s, ∑ θ, ∑ a, (P {x | x.1 = s ∧ (x.2 t).1 = θ ∧ (x.2 t).2.2 = a}).toReal * u a θ s := by
    rw [← integral_map (Measurable.of_discrete (f := pick t)).aemeasurable (Measurable.of_discrete (f := val)).aestronglyMeasurable]
    rw [integral_fintype (Integrable.of_finite (f := val)),Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type,measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),smul_eq_mul]
    simp [pick,val,Set.preimage,Prod.ext_iff]
  change (∫ x, (1 / (T:ℝ)) * ∑ t, val (pick t x) ∂P) = _
  rw [integral_const_mul,integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  simp_rw [pe]
  unfold occupation
  simp_rw [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl; intro s _
  rw [sum_comm]
  apply sum_congr rfl; intro θ _
  rw [sum_comm]
