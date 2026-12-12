-- Prove2me | solution 1 for C89cBilinearRefinement.zm1_eq_true_of_F2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:23:02.317522+00:00
-- url     : https://prove2.me/submissions/c5cdc3c5-2ec1-42f3-8e9c-960431c2a2fc

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution (ps : List (Bool × Bool)) (zm1 : Bool)
    (hF : inF ps false zm1 = true) : zm1 = true := by
  simp [inF] at hF
  exact hF.1
