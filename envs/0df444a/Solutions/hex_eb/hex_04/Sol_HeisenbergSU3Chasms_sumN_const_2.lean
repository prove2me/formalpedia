-- Prove2me | solution 2 for HeisenbergSU3Chasms.sumN_const
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:02:37.509274+00:00
-- url     : https://prove2.me/submissions/2628dfe9-3dd2-47e0-8b39-0dc1421ee259

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem solution (n : Nat) (c : Rat) :
    sumN n (fun _ => c) = (n : Rat) * c := by
  induction n with
  | zero => simp only [sumN]; grind
  | succ k ih =>
    simp only [sumN, ih]
    have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
    rw [hcast]; grind
