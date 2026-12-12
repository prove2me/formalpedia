-- Prove2me | solution 1 for C89cBilinearRefinement.xorFirsts_eq_false_of_F1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:28:57.284308+00:00
-- url     : https://prove2.me/submissions/31d731e4-df96-4d4a-8296-004a75c87c50

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG
import Theorems.hex_99.hex_8d.Thm_C89cBilinearRefinement_n2Parity_eq_xorFirsts_of_allEqual

open C89cBilinearRefinement

theorem solution (ps : List (Bool × Bool)) (zm1 : Bool)
    (hF : inF ps true zm1 = true) : xorFirsts ps = false := by
  simp only [inF, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false,
             Bool.and_eq_true, Bool.not_eq_true'] at hF
  rw [← n2Parity_eq_xorFirsts_of_allEqual ps hF.1, hF.2]
