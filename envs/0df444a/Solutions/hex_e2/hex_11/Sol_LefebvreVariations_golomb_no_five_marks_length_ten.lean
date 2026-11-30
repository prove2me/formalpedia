-- Prove2me | solution 1 for LefebvreVariations.golomb_no_five_marks_length_ten
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T14:42:04.93981+00:00
-- url     : https://prove2.me/submissions/52787997-e4bb-45e5-b508-30b1372d6b4a

import Mathlib

theorem solution :
    ¬ ∃ (ruler : Finset ℕ),
      ruler.card = 5 ∧ (∀ m ∈ ruler, m ≤ 10) ∧
    ∀ a b c d : ℕ, a ∈ ruler → b ∈ ruler → c ∈ ruler → d ∈ ruler →
        a ≠ b → c ≠ d → (a - b : ℤ) = (c - d : ℤ) → a = c ∧ b = d := by
  rintro ⟨R, hc, hm, hg⟩
  have hR : R ∈ (Finset.range 11).powersetCard 5 := by
    rw [Finset.mem_powersetCard]
    exact ⟨fun x hx => Finset.mem_range.mpr (by have := hm x hx; omega), hc⟩
  have key : ∀ R ∈ (Finset.range 11).powersetCard 5, ¬ (∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, ∀ d ∈ R,
      a ≠ b → c ≠ d → ((a : ℤ) - b = c - d) → a = c ∧ b = d) := by
    decide +kernel
  exact key R hR (fun a ha b hb c hc d hd => hg a b c d ha hb hc hd)
