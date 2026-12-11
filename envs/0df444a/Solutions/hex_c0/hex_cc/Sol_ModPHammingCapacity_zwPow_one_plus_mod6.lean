-- Prove2me | solution 1 for ModPHammingCapacity.zwPow_one_plus_mod6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:23:25.11647+00:00
-- url     : https://prove2.me/submissions/68cf0099-a35f-49a7-843e-d8bd57518444

import Mathlib
import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
open ModPHammingCapacity

theorem solution (m : Nat) :
    zwPow (1, 1) m = zwPow (1, 1) (m % 6) := by
  have h6 : zwPow (1, 1) 6 = (1, 0) := by decide
  have key : ∀ n, zwPow (1, 1) (6 * n + m % 6) = zwPow (1, 1) (m % 6) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have : ∀ j, zwPow (1,1) (6 + j) = zwPow (1,1) j := by
        intro j
        induction j with
        | zero => simpa [zwPow] using h6
        | succ j ihj =>
          rw [← Nat.add_assoc]; simp only [zwPow]; rw [ihj]
      rw [show 6 * (n+1) + m % 6 = 6 + (6 * n + m % 6) by omega, this, ih]
  conv_lhs => rw [← Nat.div_add_mod m 6]
  exact key (m / 6)
