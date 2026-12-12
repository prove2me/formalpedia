-- Prove2me | solution 1 for Airr_8Q9A9K.twoparam_odd_sq_mod8
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:21:44.119159+00:00
-- url     : https://prove2.me/submissions/549fc4ef-bf56-4ad8-a2da-28161c4e6f87

import Definitions.hex_25.hex_9b.Def_BealLevel3Collapse_8Q9A9K
import Theorems.hex_76.hex_cb.Thm_Airr_8Q9A9K_int_pow_emod

open Airr_8Q9A9K

theorem solution (y : Int) (hy : y % 2 = 1) (k : Nat) :
    (y ^ k) ^ 2 % 8 = 1 := by
  have hpow_odd : (y ^ k) % 2 = 1 := by
    rw [int_pow_emod y k 2, hy, Int.one_pow]
    decide
  rw [int_pow_emod (y ^ k) 2 8]
  have hr : (y ^ k) % 8 = 1 ∨ (y ^ k) % 8 = 3 ∨ (y ^ k) % 8 = 5 ∨ (y ^ k) % 8 = 7 := by omega
  rcases hr with h | h | h | h <;> rw [h] <;> decide
