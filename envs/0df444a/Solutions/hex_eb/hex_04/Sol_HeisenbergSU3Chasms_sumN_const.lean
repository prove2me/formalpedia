-- Prove2me | solution 1 for HeisenbergSU3Chasms.sumN_const
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:02:19.615692+00:00
-- url     : https://prove2.me/submissions/9b0f68b7-ad7b-4097-be5d-7264cb95cf9e

import Mathlib
import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem solution (n : Nat) (c : Rat) :
    sumN n (fun _ => c) = (n : Rat) * c := by
  induction n with
  | zero => simp [sumN]
  | succ k ih => simp only [sumN, ih]; push_cast; ring
