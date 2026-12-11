-- Prove2me | solution 1 for HeisenbergSU3Chasms.sumN_zero_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:59:57.771421+00:00
-- url     : https://prove2.me/submissions/e3629b53-67db-4e9f-a2e1-5bd8e0674a3b

import Mathlib
import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem solution (n : Nat) (f : Nat → Rat) (h : ∀ i, i < n → f i = 0) :
    sumN n f = 0 := by
  induction n with
  | zero => simp [sumN]
  | succ k ih =>
    simp only [sumN]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]; simp
