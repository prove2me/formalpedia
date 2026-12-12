-- Prove2me | solution 1 for C89cBilinearRefinement.thm_U_rank2_OR_degeneration
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:28:24.252228+00:00
-- url     : https://prove2.me/submissions/73e13e17-b78c-427a-ad0b-c655ff74d891

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG
import Theorems.hex_21.hex_9f.Thm_C89cBilinearRefinement_allPairXor_false_eq_allEqual
import Theorems.hex_57.hex_c6.Thm_C89cBilinearRefinement_allPairXor_true_eq_allDiff
import Theorems.hex_e9.hex_90.Thm_C89cBilinearRefinement_n2Parity_eq_false_of_allDiff
import Theorems.hex_99.hex_8d.Thm_C89cBilinearRefinement_n2Parity_eq_xorFirsts_of_allEqual

open C89cBilinearRefinement

theorem solution (ps : List (Bool × Bool)) (zm2 zm1 : Bool)
    (hU : inU ps zm2 = true) :
    Q_ell ps zm2 zm1 = (ell1 ps zm2 zm1 || ell2 ps zm2 zm1) := by
  unfold inU at hU
  cases zm2
  · rw [allPairXor_false_eq_allEqual] at hU
    have hn2 := n2Parity_eq_xorFirsts_of_allEqual ps hU
    simp only [Q_ell, ell1, ell2, Bool.false_or, hn2]
    cases zm1 <;> cases xorFirsts ps <;> rfl
  · rw [allPairXor_true_eq_allDiff] at hU
    have hn2 := n2Parity_eq_false_of_allDiff ps hU
    simp [Q_ell, ell1, ell2, hn2]
