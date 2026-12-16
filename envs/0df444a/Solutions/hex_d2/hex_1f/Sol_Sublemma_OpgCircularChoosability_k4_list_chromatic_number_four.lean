-- Prove2me | solution 1 for Sublemma.OpgCircularChoosability.k4_list_chromatic_number_four
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T05:34:50.026568+00:00
-- url     : https://prove2.me/submissions/661cd8c0-0b3f-47aa-b1f6-eb6668039da5

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
theorem solution :
    (∀ (p : ℕ) (L : Fin 4 → Finset (Fin p)), (∀ v, 4 ≤ (L v).card) →
      ∃ c : Fin 4 → Fin p, (∀ v, c v ∈ L v) ∧ Function.Injective c) ∧
    ¬ ∃ c : Fin 4 → Fin 3, Function.Injective c := by
  refine ⟨?_, ?_⟩
  · intro p L hL
    have ne : ∀ (v : Fin 4) (t : Finset (Fin p)), t.card < 4 → (L v \ t).Nonempty := by
      intro v t ht
      rw [← Finset.card_pos]
      have := Finset.le_card_sdiff t (L v)
      have := hL v
      omega
    obtain ⟨c0, h0⟩ := ne 0 ∅ (by simp)
    obtain ⟨c1, h1⟩ := ne 1 {c0} (by simp)
    have hc2 : ({c0, c1} : Finset (Fin p)).card < 4 :=
      lt_of_le_of_lt Finset.card_le_two (by omega)
    obtain ⟨c2, h2⟩ := ne 2 {c0, c1} hc2
    have hc3 : ({c0, c1, c2} : Finset (Fin p)).card < 4 :=
      lt_of_le_of_lt Finset.card_le_three (by omega)
    obtain ⟨c3, h3⟩ := ne 3 {c0, c1, c2} hc3
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or,
      Finset.notMem_empty, not_false_eq_true, and_true] at h0 h1 h2 h3
    refine ⟨![c0, c1, c2, c3], ?_, ?_⟩
    · intro v
      match v with
      | ⟨0, _⟩ => exact h0
      | ⟨1, _⟩ => exact h1.1
      | ⟨2, _⟩ => exact h2.1
      | ⟨3, _⟩ => exact h3.1
    · intro i j hij
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => rfl
      | ⟨1, _⟩, ⟨1, _⟩ => rfl
      | ⟨2, _⟩, ⟨2, _⟩ => rfl
      | ⟨3, _⟩, ⟨3, _⟩ => rfl
      | ⟨0, _⟩, ⟨1, _⟩ => exact absurd hij.symm h1.2
      | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij h1.2
      | ⟨0, _⟩, ⟨2, _⟩ => exact absurd hij.symm h2.2.1
      | ⟨2, _⟩, ⟨0, _⟩ => exact absurd hij h2.2.1
      | ⟨1, _⟩, ⟨2, _⟩ => exact absurd hij.symm h2.2.2
      | ⟨2, _⟩, ⟨1, _⟩ => exact absurd hij h2.2.2
      | ⟨0, _⟩, ⟨3, _⟩ => exact absurd hij.symm h3.2.1
      | ⟨3, _⟩, ⟨0, _⟩ => exact absurd hij h3.2.1
      | ⟨1, _⟩, ⟨3, _⟩ => exact absurd hij.symm h3.2.2.1
      | ⟨3, _⟩, ⟨1, _⟩ => exact absurd hij h3.2.2.1
      | ⟨2, _⟩, ⟨3, _⟩ => exact absurd hij.symm h3.2.2.2
      | ⟨3, _⟩, ⟨2, _⟩ => exact absurd hij h3.2.2.2
  · rintro ⟨c, hc⟩
    have := Fintype.card_le_of_injective c hc
    rw [Fintype.card_fin, Fintype.card_fin] at this
    omega

