-- Prove2me | solution 2 for HeisenbergSU3Chasms.sumN_zero_of
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:01:30.274432+00:00
-- url     : https://prove2.me/submissions/462a9205-c0e6-4731-aedf-f50c7a2f1c31

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem solution (n : Nat) (f : Nat → Rat) (h : ∀ i, i < n → f i = 0) :
    sumN n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumN]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]
    grind
