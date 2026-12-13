-- Prove2me | solution 1 for MindUploadOpen.CanonicalDegree.pseudo_membership
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T03:14:44.87965+00:00
-- url     : https://prove2.me/submissions/a5a6d047-2bc4-4a3e-82f5-dc477838abe9

import Definitions.hex_9d.hex_1b.Def_MOP_CanonicalDegree
import Mathlib

open MindUploadOpen.ConvexCodes MindUploadOpen.CanonicalDegree
theorem solution
    (n : ℕ) (C : Code n) (s t : Finset (Fin n)) (hst : Disjoint s t) :
    pseudo s t ∈ neuralIdeal C ↔
      ¬ ∃ c ∈ C, s ⊆ c ∧ Disjoint t c := by
  classical
  constructor
  · rintro hmem ⟨c, hc, hsc, htc⟩
    let v : Fin n → ZMod 2 := fun i => if i ∈ c then 1 else 0
    have hker : neuralIdeal C ≤ RingHom.ker (MvPolynomial.eval v) := by
      unfold neuralIdeal
      rw [Ideal.span_le]
      rintro f ⟨c', hc', rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      have hne : c' ≠ c := fun h => hc' (h ▸ hc)
      obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ c' ↔ i ∈ c) := by
        by_contra h
        exact hne (Finset.ext (fun i => by_contra (fun hh => h ⟨i, hh⟩)))
      unfold pseudo
      rw [map_mul, mul_eq_zero]
      by_cases h1 : i ∈ c'
      · left
        have h2 : i ∉ c := fun h => hi ⟨fun _ => h, fun _ => h1⟩
        rw [map_prod]; exact Finset.prod_eq_zero h1 (by simp [v, h2])
      · right
        have h2 : i ∈ c := by tauto
        rw [map_prod]
        exact Finset.prod_eq_zero (i := i) (by simp [h1]) (by simp [v, h2])
    have := hker hmem
    rw [RingHom.mem_ker] at this
    simp only [pseudo, map_mul, map_prod, MvPolynomial.eval_X, map_sub, map_one] at this
    rw [Finset.prod_eq_one (fun i hi => by simp [v, hsc hi]),
      Finset.prod_eq_one (fun j hj => by simp [v, Finset.disjoint_left.1 htc hj]), one_mul] at this
    exact one_ne_zero this
  · intro hno
    set R := Finset.univ \ (s ∪ t) with hR
    have expand : pseudo s t = ∑ A ∈ R.powerset, pseudo (s ∪ A) (Finset.univ \ (s ∪ A)) := by
      have one : (∏ k ∈ R, (MvPolynomial.X k + (1 - MvPolynomial.X k)) : NeuralPolynomial n) = 1 := by
        simp
      calc pseudo s t = pseudo s t * ∏ k ∈ R, (MvPolynomial.X k + (1 - MvPolynomial.X k)) := by
            rw [one, mul_one]
        _ = ∑ A ∈ R.powerset, pseudo s t * ((∏ k ∈ A, MvPolynomial.X k) *
              ∏ k ∈ R \ A, (1 - MvPolynomial.X k)) := by
          rw [Finset.prod_add, Finset.mul_sum]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro A hA
          rw [Finset.mem_powerset] at hA
          have dsA : Disjoint s A := Finset.disjoint_left.2 (fun j hj hjA => by
            have := hA hjA; simp [hR] at this; tauto)
          have dtRA : Disjoint t (R \ A) := Finset.disjoint_left.2 (fun j hj hjA => by
            simp [hR] at hjA; tauto)
          have eq : Finset.univ \ (s ∪ A) = t ∪ (R \ A) := by
            ext j
            have h1 : j ∈ A → j ∈ R := fun h => hA h
            simp only [hR, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and] at h1 ⊢
            have : j ∈ s → j ∉ t := fun h => Finset.disjoint_left.1 hst h
            tauto
          unfold pseudo
          rw [eq, Finset.prod_union dsA, Finset.prod_union dtRA]
          ring
    rw [expand]
    refine sum_mem (fun A hA => Ideal.subset_span ⟨s ∪ A, ?_, rfl⟩)
    intro hmemC
    apply hno
    rw [Finset.mem_powerset] at hA
    refine ⟨s ∪ A, hmemC, Finset.subset_union_left, ?_⟩
    rw [Finset.disjoint_union_right]
    exact ⟨hst.symm, Finset.disjoint_left.2 (fun j hj hjA => by
      have := hA hjA; simp [hR] at this; tauto)⟩
