-- Prove2me | solution 1 for CalibMechDesign.trueTypePathLaw
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:57:31.721054+00:00
-- url     : https://prove2.me/submissions/b385805b-c788-4a0a-820d-e5e25d90ba25

import Definitions.hex_13.hex_a5.Def_CalibMechDesign_Dynamic
open CalibMechDesign MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

private theorem stepType {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (f : Θ → ℝ) (a0 : A) (φ : DynMech S M A) (hφ : φ.IsMarkov) (st : AgentStrategy Θ M A) (hs : st.IsValid)
    (t : ℕ) (s : S) (h : Fin t → Rec Θ M A) (θ : Θ) :
    stepLaw f a0 φ st t (s,h) {r | r.1 = θ} = ENNReal.ofReal (f θ) := by
  classical
  have : IsMarkovKernel (φ.κ t) := hφ t
  have : IsMarkovKernel (st.σ t) := (hs t).2.2
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  unfold stepLaw
  simp only [Measure.finsetSum_apply,Measure.smul_apply,Measure.add_apply,smul_eq_mul,
    Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete,Set.indicator_apply,Set.mem_setOf_eq,Pi.one_apply]
  have he (j : Θ) (m : M) : (fun a : A => (j, Sum.inl m, a)) ⁻¹' {r : Rec Θ M A | r.1 = θ} =
      if j = θ then Set.univ else ∅ := by by_cases h : j = θ <;> ext <;> simp [h]
  simp only [he]; rw [sum_eq_single θ]
  · simp only [ite_true,measure_univ,lintegral_one,mul_one,if_pos rfl]
    rw [← ENNReal.ofReal_add ((hs t).2.1 _).1 (sub_nonneg.mpr ((hs t).2.1 _).2)]; simp
  · intro j _ hj; simp [hj]
  · simp

theorem solution {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) (f : Θ → ℝ) (a0 : A) (φ : DynMech S M A) (hφ : φ.IsMarkov)
    (st : AgentStrategy Θ M A) (hs : st.IsValid) (T : ℕ) (s : S) (θ : Fin T → Θ) :
    playLaw ρ f a0 φ st T {x | x.1 = s ∧ ∀ i, (x.2 i).1 = θ i} =
      ρ {s} * ∏ i, ENNReal.ofReal (f (θ i)) := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  induction T with
  | zero =>
    rw [playLaw,Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]; simp [Set.preimage]
  | succ t ih =>
    let B : Set (S × (Fin t → Rec Θ M A)) := {x | x.1 = s ∧ ∀ i, (x.2 i).1 = θ i.castSucc}
    let C : Set (S × (Fin (t+1) → Rec Θ M A)) := {x | x.1 = s ∧ ∀ i, (x.2 i).1 = θ i}
    have he (x : S × (Fin t → Rec Θ M A)) :
        (fun r => (x.1,Fin.snoc (α := fun _ : Fin (t+1) => Rec Θ M A) x.2 r)) ⁻¹' C =
          if x ∈ B then {r | r.1 = θ (Fin.last t)} else ∅ := by
      ext r
      have hi : (∀ i : Fin (t+1), ((Fin.snoc (α := fun _ : Fin (t+1) => Rec Θ M A) x.2 r) i).1 = θ i) ↔
          (∀ i : Fin t, (x.2 i).1 = θ i.castSucc) ∧ r.1 = θ (Fin.last t) := by
        constructor
        · intro h; exact ⟨fun i => by simpa using h i.castSucc,by simpa using h (Fin.last t)⟩
        · rintro ⟨h1,h2⟩ i
          exact Fin.lastCases (by simpa using h2) (fun j => by simpa using h1 j) i
      by_cases hx : x ∈ B
      · rw [if_pos hx]; change (x.1 = s ∧ _) ↔ r.1 = _
        rw [hi]; exact ⟨fun h => h.2.2,fun h => ⟨hx.1,hx.2,h⟩⟩
      · rw [if_neg hx]; change (x.1 = s ∧ _) ↔ False
        rw [hi]; exact ⟨fun h => hx ⟨h.1,h.2.1⟩,False.elim⟩
    change playLaw ρ f a0 φ st (t+1) C = _
    rw [playLaw,Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
    calc
      _ = ∫⁻ x, B.indicator (fun _ => ENNReal.ofReal (f (θ (Fin.last t)))) x ∂playLaw ρ f a0 φ st t := by
        apply lintegral_congr; intro x
        rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,he]
        by_cases hx : x ∈ B
        · rw [if_pos hx,Set.indicator_of_mem hx]; exact stepType f a0 φ hφ st hs t x.1 x.2 _
        · simp [hx]
      _ = _ := by
        rw [lintegral_indicator MeasurableSet.of_discrete,lintegral_const,Measure.restrict_apply_univ]
        rw [show playLaw ρ f a0 φ st t B = _ from ih (Fin.init θ),Fin.prod_univ_castSucc]
        simp [Fin.init,mul_comm,mul_left_comm,mul_assoc]
