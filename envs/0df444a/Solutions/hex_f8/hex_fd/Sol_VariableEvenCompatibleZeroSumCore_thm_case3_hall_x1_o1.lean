-- Prove2me | solution 1 for VariableEvenCompatibleZeroSumCore.thm_case3_hall_x1_o1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:39:57.7124+00:00
-- url     : https://prove2.me/submissions/ddffbd9b-e2f3-48e4-880a-6f6d78405b78

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem solution (K p d1 : Nat)
    (hK : 4 ≤ K) (h3p_le : 3 * p ≤ 2 * K)
    (hd1_K : d1 ≤ K - 3) (hd1_M : d1 ≤ 2 * K - 3 * p) :
    d1 ≤ (2 * K - 3 * p) - (K + 3 - 3 * p) := by
  omega
