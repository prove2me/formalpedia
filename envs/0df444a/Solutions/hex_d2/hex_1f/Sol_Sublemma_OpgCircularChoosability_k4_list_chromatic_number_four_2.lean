-- Prove2me | solution 2 for Sublemma.OpgCircularChoosability.k4_list_chromatic_number_four
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T05:34:52.265484+00:00
-- url     : https://prove2.me/submissions/f9dc21ca-72d6-400d-a73a-723363dbe92f

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

theorem solution :
    (∀ (p : ℕ) (L : Fin 4 → Finset (Fin p)), (∀ v, 4 ≤ (L v).card) →
      ∃ c : Fin 4 → Fin p, (∀ v, c v ∈ L v) ∧ Function.Injective c) ∧
    ¬ ∃ c : Fin 4 → Fin 3, Function.Injective c := by
  refine ⟨?_, ?_⟩
  · intro p L h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    obtain ⟨a, ha⟩ : (L 0).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b, hb, hb'⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a}) (t := L 1)
      (by rw [Finset.card_singleton]; omega)
    obtain ⟨c, hc, hc'⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a, b}) (t := L 2)
      (by have := Finset.card_le_two (a := a) (b := b); omega)
    obtain ⟨d, hd, hd'⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a, b, c}) (t := L 3)
      (by have := Finset.card_le_three (a := a) (b := b) (c := c); omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb' hc' hd'
    refine ⟨![a, b, c, d], ?_, ?_⟩
    · intro v
      fin_cases v <;> simpa
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · rintro ⟨c, hc⟩
    have := Fintype.card_le_of_injective c hc
    simp at this
