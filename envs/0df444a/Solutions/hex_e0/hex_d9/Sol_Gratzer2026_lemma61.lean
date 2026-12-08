-- Prove2me | solution 1 for Gratzer2026.lemma61
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T09:13:56.296131+00:00
-- url     : https://prove2.me/submissions/19854ed1-fb8a-4e6c-8189-937585ae0cea

import Definitions.hex_70.hex_ec.Def_Gratzer2026_Defs
import Mathlib
open Gratzer2026

open Classical in
theorem solution {P : Type*} [PartialOrder P] [Fintype P] (p : P) (hp : IsMin p) :
    ((Finset.univ.filter fun I : Finset P => ∀ x ∈ I, ∀ y, y ≤ x → y ∈ I).filter
        fun I => p ∈ I).card =
      ((Finset.univ.filter fun I : Finset P => ∀ x ∈ I, ∀ y, y ≤ x → y ∈ I).filter
        fun I => p ∉ I).card +
      ((Finset.univ.filter fun I : Finset P => ∀ x ∈ I, ∀ y, y ≤ x → y ∈ I).filter
        fun I => ∃ q ∈ I, p < q).card := by
  set D := Finset.univ.filter fun I : Finset P => ∀ x ∈ I, ∀ y, y ≤ x → y ∈ I with hD
  have hmem : ∀ I, I ∈ D ↔ ∀ x ∈ I, ∀ y, y ≤ x → y ∈ I := by
    intro I; simp [hD]
  rw [← Finset.card_filter_add_card_filter_not (s := D.filter fun I => p ∈ I)
    (p := fun I => ∃ q ∈ I, p < q), add_comm]
  congr 1
  · apply Finset.card_nbij' (fun I => I.erase p) (fun J => insert p J)
    · intro I hI
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_coe, Set.mem_ofPred_eq] at hI ⊢
      obtain ⟨⟨hID, hpI⟩, hQ⟩ := hI
      refine ⟨?_, by simp⟩
      rw [hmem] at hID ⊢
      intro x hx y hy
      rw [Finset.mem_erase] at hx ⊢
      refine ⟨?_, hID x hx.2 y hy⟩
      rintro rfl
      exact hQ ⟨x, hx.2, lt_of_le_of_ne hy (Ne.symm hx.1)⟩
    · intro J hJ
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_coe, Set.mem_ofPred_eq] at hJ ⊢
      obtain ⟨hJD, hpJ⟩ := hJ
      rw [hmem] at hJD
      refine ⟨⟨?_, Finset.mem_insert_self p J⟩, ?_⟩
      · rw [hmem]
        intro x hx y hy
        rw [Finset.mem_insert] at hx ⊢
        rcases hx with rfl | hx
        · exact Or.inl (hp.eq_of_le hy)
        · exact Or.inr (hJD x hx y hy)
      · rintro ⟨q, hq, hpq⟩
        rw [Finset.mem_insert] at hq
        rcases hq with rfl | hq
        · exact lt_irrefl _ hpq
        · exact hpJ (hJD q hq p hpq.le)
    · intro I hI
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_coe, Set.mem_ofPred_eq] at hI
      exact Finset.insert_erase hI.1.2
    · intro J hJ
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_coe, Set.mem_ofPred_eq] at hJ
      exact Finset.erase_insert hJ.2
  · rw [Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro I hI
    rw [hmem] at hI
    constructor
    · exact fun h => h.2
    · rintro ⟨q, hq, hpq⟩
      exact ⟨hI q hq p hpq.le, q, hq, hpq⟩


