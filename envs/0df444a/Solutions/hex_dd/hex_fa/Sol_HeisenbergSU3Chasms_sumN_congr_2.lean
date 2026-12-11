-- Prove2me | solution 2 for HeisenbergSU3Chasms.sumN_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:01:41.567626+00:00
-- url     : https://prove2.me/submissions/4307b215-657d-4ca0-aaf9-5679a394a2ca

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem solution (n : Nat) (f g : Nat → Rat) (h : ∀ i, i < n → f i = g i) :
    sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumN]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]
