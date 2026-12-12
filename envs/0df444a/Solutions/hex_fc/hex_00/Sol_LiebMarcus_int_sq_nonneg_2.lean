-- Prove2me | solution 2 for LiebMarcus.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:39:24.266428+00:00
-- url     : https://prove2.me/submissions/ed94907c-b590-489c-aead-bf1e34376123

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at hmul
    exact hmul
