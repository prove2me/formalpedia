-- Prove2me | solution 2 for OrientedProductFreeDichotomy.cardFinAux_disjoint_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:06:04.640355+00:00
-- url     : https://prove2.me/submissions/66437897-392c-4221-bb96-8d82f4b0d350

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem solution {n : Nat} (P Q : Fin n → Bool)
    (hDisj : ∀ x : Fin n, P x = true → Q x = false) :
    ∀ (k : Nat) (hk : k ≤ n),
      cardFinAux (fun x => P x || Q x) k hk = cardFinAux P k hk + cardFinAux Q k hk
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := solution P Q hDisj k (Nat.le_of_succ_le hk)
    dsimp [cardFinAux]
    rw [ih]
    cases hp : P ⟨k, hk⟩
    · cases hq : Q ⟨k, hk⟩
      · rw [Bool.false_or]; rfl
      · rw [Bool.false_or]; exact Nat.add_assoc _ _ _
    · have hq : Q ⟨k, hk⟩ = false := hDisj ⟨k, hk⟩ hp
      rw [hq, Bool.true_or]
      exact Nat.add_right_comm _ _ _
