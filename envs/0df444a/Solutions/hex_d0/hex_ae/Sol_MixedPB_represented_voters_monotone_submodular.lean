-- Prove2me | solution 1 for MixedPB.represented_voters_monotone_submodular
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:28:48.186487+00:00
-- url     : https://prove2.me/submissions/13b5bdaf-b51e-44cd-874f-7bd3ef1dbc60

import Definitions.hex_ba.hex_4c.Def_MixedPB_Representation
set_option autoImplicit false
open MixedPB Finset

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] (I : Instance n P) :
    (∀ S T : Finset P, S ⊆ T → representedVoters I S ⊆ representedVoters I T) ∧
    (∀ S T : Finset P, representedVoters I (S ∪ T) = representedVoters I S ∪ representedVoters I T) ∧
    (∀ S T : Finset P,
      (representedVoters I (S ∪ T)).card + (representedVoters I (S ∩ T)).card ≤
        (representedVoters I S).card + (representedVoters I T).card) ∧
    (∀ (S T : Finset P) (p : P), S ⊆ T →
      (representedVoters I (insert p T)).card + (representedVoters I S).card ≤
        (representedVoters I (insert p S)).card + (representedVoters I T).card) := by
  have mono : ∀ S T : Finset P, S ⊆ T → representedVoters I S ⊆ representedVoters I T := by
    intro S T h i hi
    simp only [representedVoters, mem_filter, mem_univ, true_and] at hi ⊢
    obtain ⟨x, hx⟩ := hi
    rw [mem_inter] at hx
    exact ⟨x, mem_inter.mpr ⟨hx.1, h hx.2⟩⟩
  have uni : ∀ S T : Finset P,
      representedVoters I (S ∪ T) = representedVoters I S ∪ representedVoters I T := by
    intro S T
    ext i
    simp only [representedVoters, mem_filter, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨x, hx⟩
      rw [mem_inter, mem_union] at hx
      rcases hx.2 with h | h
      · exact Or.inl ⟨x, mem_inter.mpr ⟨hx.1, h⟩⟩
      · exact Or.inr ⟨x, mem_inter.mpr ⟨hx.1, h⟩⟩
    · rintro (⟨x, hx⟩ | ⟨x, hx⟩) <;> rw [mem_inter] at hx
      · exact ⟨x, mem_inter.mpr ⟨hx.1, mem_union_left _ hx.2⟩⟩
      · exact ⟨x, mem_inter.mpr ⟨hx.1, mem_union_right _ hx.2⟩⟩
  have lat : ∀ S T : Finset P,
      (representedVoters I (S ∪ T)).card + (representedVoters I (S ∩ T)).card ≤
        (representedVoters I S).card + (representedVoters I T).card := by
    intro S T
    rw [uni, ← card_union_add_card_inter (representedVoters I S)]
    apply Nat.add_le_add_left
    apply card_le_card
    exact subset_inter (mono _ _ inter_subset_left) (mono _ _ inter_subset_right)
  refine ⟨mono, uni, lat, ?_⟩
  intro S T p h
  have h1 : insert p S ∪ T = insert p T := by
    ext x; simp only [mem_union, mem_insert]
    constructor
    · rintro ((rfl | hx) | hx)
      · exact Or.inl rfl
      · exact Or.inr (h hx)
      · exact Or.inr hx
    · rintro (rfl | hx)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr hx
  have h2 : S ⊆ insert p S ∩ T := subset_inter (subset_insert _ _) h
  have := lat (insert p S) T
  rw [h1] at this
  have h3 := card_le_card (mono _ _ h2)
  omega
