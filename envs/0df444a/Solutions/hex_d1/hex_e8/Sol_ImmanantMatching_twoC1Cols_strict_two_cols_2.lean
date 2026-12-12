-- Prove2me | solution 2 for ImmanantMatching.twoC1Cols_strict_two_cols
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:57:24.462587+00:00
-- url     : https://prove2.me/submissions/1dcdff54-de9f-4979-99f9-c4fe87aa47ca

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G
import Theorems.hex_47.hex_a9.Thm_ImmanantMatching_twoC1Cols_ge_neg_choose
import Theorems.hex_f3.hex_f7.Thm_ImmanantMatching_twoC1Cols_shift

open ImmanantMatching

theorem solution (c : Nat) (rest : List Nat) (hS : sumCols rest ≥ 1) :
    twoC1Cols 0 (c :: rest) >
      -((sumCols (c :: rest) : Int) * ((sumCols (c :: rest) : Int) - 1)) := by
  have ih := twoC1Cols_ge_neg_choose rest
  have hsh := twoC1Cols_shift 0 1 rest
  simp only [Nat.zero_add] at hsh
  simp only [twoC1Cols, sumCols, Nat.zero_add, hsh]
  have hprod : (sumCols rest : Int) * ((c : Int) + 1) ≥ 1 := by
    have h1 : (sumCols rest : Int) ≥ 1 := by omega
    have h2 : (c : Int) + 1 ≥ 1 := by omega
    exact Int.mul_le_mul h1 h2 (by decide) (by omega)
  have hpos : 2 * (sumCols rest : Int) * ((c : Int) + 1) ≥ 2 := by grind
  grind
