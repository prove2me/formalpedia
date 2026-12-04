-- Prove2me | solution 1 for LefebvreLemmas.comb_schur_number_two
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:36:56.864497+00:00
-- url     : https://prove2.me/submissions/ea2eb17c-433c-483d-a79d-9c028848c2cd

import Mathlib

set_option autoImplicit false
theorem solution :
    (∀ c : ℕ → Bool, ∃ x y, 1 ≤ x ∧ x ≤ y ∧ x + y ≤ 5 ∧ c x = c y ∧ c x = c (x + y)) ∧
    (∃ c : ℕ → Bool, ∀ x y, 1 ≤ x → x ≤ y → x + y ≤ 4 → ¬ (c x = c y ∧ c x = c (x + y))) := by
  constructor
  · intro c
    by_contra h
    push_neg at h
    have a := h 1 1 (by decide) (by decide) (by decide)
    have b := h 1 2 (by decide) (by decide) (by decide)
    have d := h 1 3 (by decide) (by decide) (by decide)
    have e := h 1 4 (by decide) (by decide) (by decide)
    have f := h 2 2 (by decide) (by decide) (by decide)
    have g := h 2 3 (by decide) (by decide) (by decide)
    norm_num at a b d e f g
    cases h1 : c 1 <;> cases h2 : c 2 <;> cases h3 : c 3 <;> cases h4 : c 4 <;> cases h5 : c 5 <;> simp_all
  · refine ⟨fun i => decide (i = 1 ∨ i = 4), ?_⟩
    intro x y hx hxy hs
    have pairs : (x = 1 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 1 ∧ y = 3) ∨ (x = 2 ∧ y = 2) := by omega
    rcases pairs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
