-- Prove2me | solution 1 for Sublemma.Wikipedia.wikipedia_minimum_overlap_problem
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T13:07:55.293744+00:00
-- url     : https://prove2.me/submissions/708fb5fa-9dc5-428e-ba39-e278c8654b1e

import Mathlib
import Definitions.hex_9a.hex_32.Def_Sublemma_Rem_wikipedia_minimum_overlap_problem

set_option autoImplicit false

open Problem

open Problem

theorem solution :
    (∃ A ∈ halves, ∀ k : Fin 15, overlap A k ≤ 2) ∧
    (∀ A ∈ halves, ∃ k : Fin 15, 2 ≤ overlap A k) := by
  refine ⟨⟨{0, 1, 3, 7}, by decide, by decide⟩, ?_⟩
  intro A hA
  have hcardA : A.card = 4 := (Finset.mem_powersetCard.mp hA).2
  have hcardC : (Finset.univ \ A).card = 4 := by
    have hsum : (Finset.univ \ A).card + A.card = (Finset.univ : Finset (Fin 8)).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    have huniv : (Finset.univ : Finset (Fin 8)).card = 8 := by decide
    omega
  let S : Finset (Fin 8 × Fin 8) := A ×ˢ (Finset.univ \ A)
  have hcardS : S.card = 16 := by
    simp only [S, Finset.card_product, hcardA, hcardC]
  let T : Finset (Fin 15) := Finset.univ.erase ⟨7, by decide⟩
  have hcardT : T.card = 14 := by decide
  let f : Fin 8 × Fin 8 → Fin 15 := fun p => ⟨p.1.val + 7 - p.2.val, by omega⟩
  have hmaps : ∀ p ∈ S, f p ∈ T := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have hne : p.1 ≠ p.2 := fun h => (Finset.mem_sdiff.mp hp2).2 (h ▸ hp1)
    have hval : p.1.val ≠ p.2.val := fun h => hne (Fin.ext h)
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h7
    have h7' : p.1.val + 7 - p.2.val = 7 := congrArg Fin.val h7
    omega
  obtain ⟨k, _, hk⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps
    (show T.card * 1 < S.card by omega)
  refine ⟨k, ?_⟩
  have heq : (S.filter fun p => f p = k) =
      (S.filter fun p => (p.1.val : ℤ) - (p.2.val : ℤ) + 7 = k.val) := by
    ext p
    simp only [Finset.mem_filter, f, Fin.ext_iff]
    constructor <;> rintro ⟨hp, h⟩ <;> exact ⟨hp, by omega⟩
  rw [overlap, ← heq]
  omega
