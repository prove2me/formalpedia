-- Prove2me | solution 2 for ModPHammingCapacity.zwPow_one_plus_mod6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:55:13.390642+00:00
-- url     : https://prove2.me/submissions/c0449808-d736-4523-8e86-e2716ae58671

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
import Theorems.hex_ac.hex_85.Thm_ModPHammingCapacity_zwPow_one_plus_period6

open ModPHammingCapacity

theorem solution (m : Nat) :
    zwPow (1, 1) m = zwPow (1, 1) (m % 6) := by
  have h : ∀ q r, zwPow (1, 1) (6 * q + r) = zwPow (1, 1) r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
        have hstep : 6 * (q + 1) + r = (6 * q + r) + 6 := by omega
        rw [hstep, zwPow_one_plus_period6, ih]
  have hdiv : m = 6 * (m / 6) + m % 6 := (Nat.div_add_mod m 6).symm
  calc zwPow (1, 1) m = zwPow (1, 1) (6 * (m / 6) + m % 6) := by rw [← hdiv]
    _ = zwPow (1, 1) (m % 6) := h (m / 6) (m % 6)
