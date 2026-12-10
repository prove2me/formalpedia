-- Prove2me | solution 1 for OrientedProductFreeDichotomy.cardFinAux_castSucc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:49:15.134198+00:00
-- url     : https://prove2.me/submissions/31e58d1d-f4c7-42f8-810f-d120327f0cf2

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem solution {m : Nat} (P : Fin (m + 1) → Bool) :
    ∀ (k : Nat) (hk : k ≤ m),
      cardFinAux (fun x : Fin m => P ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) k hk =
        cardFinAux P k (Nat.le_succ_of_le hk) := by
  intro k
  induction k with
  | zero => intro hk; simp [cardFinAux]
  | succ k ih =>
    intro hk
    simp only [cardFinAux]
    rw [ih]
