-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_9_4_pair_choices
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:49:42.398853+00:00
-- url     : https://prove2.me/submissions/4653ff79-6586-4372-8bb1-b1caa314401a

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

theorem solution :
    (∀ (n : ℕ) (S : Finset (Fin n)), S.card + 2 ≤ n →
      ∃ r : Finset (Fin n), r.card = 2 ∧ Disjoint r S) ∧
    (∀ (n : ℕ), 8 ≤ n → ∀ (P e ab : Finset (Fin n)), P.card = 2 → e.card = 2 → ab.card = 2 →
      (P ∩ e).Nonempty →
      ∃ r : Finset (Fin n), r.card = 2 ∧ Disjoint r (P ∪ e ∪ ab)) ∧
    (∀ (n : ℕ) (W ab : Finset (Fin n)) (k : Fin n), 4 ≤ W.card → ab.card = 2 →
      (∃ c ∈ ab, c ∉ W) →
      ∃ r : Finset (Fin n), r.card = 2 ∧ r ⊆ W \ (insert k ab)) := by
  have avoid : ∀ (n : ℕ) (S : Finset (Fin n)), S.card + 2 ≤ n →
      ∃ r : Finset (Fin n), r.card = 2 ∧ Disjoint r S := by
    intro n S hS
    have hc : 2 ≤ Sᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
    obtain ⟨r, hr, hrc⟩ := Finset.exists_subset_card_eq hc
    exact ⟨r, hrc, Finset.disjoint_of_subset_left hr disjoint_compl_left⟩
  refine ⟨avoid, ?_, ?_⟩
  · intro n hn P e ab hP he hab hPe
    apply avoid
    have h1 : (P ∪ e).card ≤ 3 := by
      have := Finset.card_union_add_card_inter P e
      have h2 : 1 ≤ (P ∩ e).card := Finset.card_pos.mpr hPe
      omega
    have := Finset.card_union_le (P ∪ e) ab
    omega
  · intro n W ab k hW hab ⟨c, hc, hcW⟩
    have hsub : W ∩ insert k ab ⊆ insert k (ab.erase c) := by
      intro z hz
      rw [Finset.mem_inter] at hz
      rcases Finset.mem_insert.mp hz.2 with h | h
      · exact Finset.mem_insert.mpr (Or.inl h)
      · apply Finset.mem_insert_of_mem
        rw [Finset.mem_erase]
        refine ⟨?_, h⟩
        rintro rfl; exact hcW hz.1
    have hcard : (W ∩ insert k ab).card ≤ 2 := by
      have := Finset.card_le_card hsub
      have h3 := Finset.card_insert_le k (ab.erase c)
      have h4 := Finset.card_erase_of_mem hc
      omega
    have hdiff : 2 ≤ (W \ insert k ab).card := by
      have := Finset.card_sdiff_add_card_inter W (insert k ab)
      omega
    obtain ⟨r, hr, hrc⟩ := Finset.exists_subset_card_eq hdiff
    exact ⟨r, hrc, hr⟩
