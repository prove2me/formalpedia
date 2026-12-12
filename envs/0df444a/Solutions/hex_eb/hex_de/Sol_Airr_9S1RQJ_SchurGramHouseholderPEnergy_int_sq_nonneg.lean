-- Prove2me | solution 1 for Airr_9S1RQJ.SchurGramHouseholderPEnergy.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:57:25.738995+00:00
-- url     : https://prove2.me/submissions/3198e987-e8fd-4468-bc89-0c4c330c5c07

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem solution (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := Int.neg_nonneg_of_nonpos h
    have heq : a * a = (-a) * (-a) := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [heq]
    exact Int.mul_nonneg h' h'
