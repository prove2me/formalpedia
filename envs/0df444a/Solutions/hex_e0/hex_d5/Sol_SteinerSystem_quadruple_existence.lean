-- Prove2me | solution 1 for SteinerSystem.quadruple_existence
-- status  : ACCEPTED   (disprove)
-- author  : @ichxorya
-- created : 2026-12-18T13:36:58.602489+00:00
-- url     : https://prove2.me/submissions/c32de927-3c46-4be4-aa1b-222f2b822e09

import Definitions.hex_f6.hex_d5.Def_SteinerSystem

theorem solution : ¬ (∀ {n : ℕ}, Nonempty (SteinerSystem n 4 3) ↔ 4 ≤ n ∧ (n % 6 = 2 ∨ n % 6 = 4)) := by
  intro h
  have := (@h 0).mp ⟨⟨∅, by simp, fun c hc => by
    exfalso
    have : c = ∅ := Finset.eq_empty_of_isEmpty c
    subst this
    simp at hc⟩⟩
  omega
