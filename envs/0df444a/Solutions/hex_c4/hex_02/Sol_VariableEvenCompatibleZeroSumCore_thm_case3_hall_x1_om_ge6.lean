-- Prove2me | solution 1 for VariableEvenCompatibleZeroSumCore.thm_case3_hall_x1_om_ge6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:40:14.472308+00:00
-- url     : https://prove2.me/submissions/4ce9136c-08d3-44d3-9dcb-5112eebdb608

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem solution (Mtot dm : Nat)
    (hM : 6 ≤ Mtot) (h2 : 2 * dm ≤ Mtot) : dm ≤ Mtot - 3 := by
  omega
