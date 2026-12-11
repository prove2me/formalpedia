-- Prove2me | solution 1 for HeisenbergSU3Chasms.sumN_congr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:59:19.953335+00:00
-- url     : https://prove2.me/submissions/ef0b00b9-149a-497e-ad56-08f8e0b6f015

import Mathlib
import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem solution (n : Nat) (f g : Nat → Rat) (h : ∀ i, i < n → f i = g i) :
    sumN n f = sumN n g := by
  induction n with
  | zero => simp [sumN]
  | succ k ih =>
    simp only [sumN]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]
