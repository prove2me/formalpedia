-- Prove2me | solution 1 for NevoPeevaHallEngine.anyFin_eq_true_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:52:36.432579+00:00
-- url     : https://prove2.me/submissions/5fbcb6e0-ec66-4e20-843b-1dae8a186898

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem solution :
    ∀ (n : Nat) (p : Fin n → Bool), anyFin n p = true ↔ ∃ i : Fin n, p i = true := by
  intro n
  induction n with
  | zero => intro p; simp [anyFin]
  | succ k ih =>
    intro p
    simp only [anyFin, Bool.or_eq_true]
    rw [ih]
    constructor
    · rintro (h | ⟨i, hi⟩)
      · exact ⟨_, h⟩
      · exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
    · rintro ⟨i, hi⟩
      by_cases hk : i.val = k
      · left; have : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hk
        subst this; exact hi
      · right; exact ⟨⟨i.val, by omega⟩, hi⟩
