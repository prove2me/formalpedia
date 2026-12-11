-- Prove2me | solution 2 for NevoPeevaHallEngine.anyFin_eq_true_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:54:12.404028+00:00
-- url     : https://prove2.me/submissions/98b3f201-3936-440c-b688-f1ed60cf647b

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem solution :
    ∀ (n : Nat) (p : Fin n → Bool), anyFin n p = true ↔ ∃ i : Fin n, p i = true
  | 0, _ => by
      constructor
      · intro h; cases h
      · rintro ⟨i, _⟩; exact absurd i.isLt (Nat.not_lt_zero _)
  | k + 1, p => by
      simp only [anyFin, Bool.or_eq_true]
      constructor
      · intro h
        cases h with
        | inl h1 => exact ⟨⟨k, Nat.lt_succ_self k⟩, h1⟩
        | inr h2 =>
            obtain ⟨i, hi⟩ := (solution k _).mp h2
            exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
      · rintro ⟨⟨v, hv⟩, hp⟩
        if hvk : v = k then
          subst hvk; exact Or.inl hp
        else
          have hlt : v < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hv) hvk
          exact Or.inr ((solution k _).mpr ⟨⟨v, hlt⟩, hp⟩)
