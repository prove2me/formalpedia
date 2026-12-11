-- Prove2me | solution 2 for OrientedProductFreeDichotomy.cardFinAux_castSucc
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:05:14.558355+00:00
-- url     : https://prove2.me/submissions/2b96ae15-0370-4597-8bea-c4233200b6ae

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem solution {m : Nat} (P : Fin (m + 1) → Bool) :
    ∀ (k : Nat) (hk : k ≤ m),
      cardFinAux (fun x : Fin m => P ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) k hk =
        cardFinAux P k (Nat.le_succ_of_le hk)
  | 0, _ => rfl
  | k + 1, hk => by
    dsimp [cardFinAux]
    rw [solution P k (Nat.le_of_succ_le hk)]
