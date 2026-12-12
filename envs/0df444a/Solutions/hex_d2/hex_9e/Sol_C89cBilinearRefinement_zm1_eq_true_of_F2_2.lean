-- Prove2me | solution 2 for C89cBilinearRefinement.zm1_eq_true_of_F2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:29:08.643097+00:00
-- url     : https://prove2.me/submissions/476329b3-c69a-487d-acae-61e990b55a0e

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution (ps : List (Bool × Bool)) (zm1 : Bool)
    (hF : inF ps false zm1 = true) : zm1 = true := by
  simp only [inF, Bool.false_and, Bool.false_or, Bool.not_false, Bool.true_and,
             Bool.and_eq_true] at hF
  exact hF.1
