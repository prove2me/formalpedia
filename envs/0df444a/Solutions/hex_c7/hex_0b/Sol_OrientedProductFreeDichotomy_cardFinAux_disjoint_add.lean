-- Prove2me | solution 1 for OrientedProductFreeDichotomy.cardFinAux_disjoint_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:47:16.582827+00:00
-- url     : https://prove2.me/submissions/766c4656-540c-4687-8457-809430b36f9f

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem solution {n : Nat} (P Q : Fin n → Bool)
    (hDisj : ∀ x : Fin n, P x = true → Q x = false) :
    ∀ (k : Nat) (hk : k ≤ n),
      cardFinAux (fun x => P x || Q x) k hk = cardFinAux P k hk + cardFinAux Q k hk := by
  intro k
  induction k with
  | zero => intro hk; simp [cardFinAux]
  | succ k ih =>
    intro hk
    simp only [cardFinAux]
    rw [ih]
    have := hDisj ⟨k, hk⟩
    cases hp : P ⟨k, hk⟩ <;> cases hq : Q ⟨k, hk⟩ <;> simp_all [boolToNat] <;> omega
