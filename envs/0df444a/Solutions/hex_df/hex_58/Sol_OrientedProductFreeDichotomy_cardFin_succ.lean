-- Prove2me | solution 1 for OrientedProductFreeDichotomy.cardFin_succ
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:05:31.149914+00:00
-- url     : https://prove2.me/submissions/d52cb28a-28ff-4243-8520-6975177786d8

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE
import Theorems.hex_eb.hex_10.Thm_OrientedProductFreeDichotomy_cardFinAux_castSucc

open OrientedProductFreeDichotomy

theorem solution {m : Nat} (P : Fin (m + 1) → Bool) :
    cardFin P = cardFin (fun x : Fin m => P ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) +
      boolToNat (P ⟨m, Nat.lt_succ_self m⟩) := by
  dsimp [cardFin, cardFinAux]
  rw [cardFinAux_castSucc P m (Nat.le_refl m)]
