-- Prove2me | solution 1 for SimplicialHodgeSNFCore.binom_self
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:14:07.717647+00:00
-- url     : https://prove2.me/submissions/dac1866c-daa2-427b-9c8e-abe206431ff7

import Definitions.hex_ee.hex_3a.Def_SimplicialHodgeSNFCore_8ETSNE

open SimplicialHodgeSNFCore

theorem solution : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
    change binom n n + binom n (n + 1) = 1
    have hgt : ∀ a b : Nat, a < b -> binom a b = 0 := by
      intro a
      induction a with
      | zero => intro b hb; cases b with | zero => omega | succ b' => rfl
      | succ a ih =>
        intro b hb
        cases b with
        | zero => omega
        | succ b' =>
          change binom a b' + binom a (b' + 1) = 0
          rw [ih b' (by omega), ih (b' + 1) (by omega)]
    rw [solution n, hgt n (n + 1) (by omega)]
