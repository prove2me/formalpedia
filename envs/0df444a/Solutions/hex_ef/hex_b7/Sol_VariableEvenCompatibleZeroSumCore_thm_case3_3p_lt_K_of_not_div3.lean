-- Prove2me | solution 1 for VariableEvenCompatibleZeroSumCore.thm_case3_3p_lt_K_of_not_div3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:39:34.34526+00:00
-- url     : https://prove2.me/submissions/b8553cf3-efff-401a-8f79-6ef40418cff5

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem solution (K p : Nat) (hle : 3 * p ≤ K) (hndiv : K % 3 ≠ 0) :
    3 * p ≤ K - 1 := by
  omega
