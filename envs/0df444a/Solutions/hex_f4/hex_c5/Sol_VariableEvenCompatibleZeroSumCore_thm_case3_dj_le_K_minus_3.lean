-- Prove2me | solution 1 for VariableEvenCompatibleZeroSumCore.thm_case3_dj_le_K_minus_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:39:46.223936+00:00
-- url     : https://prove2.me/submissions/1bde2f39-4c30-4339-8c3f-2e0b92bb48c6

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem solution (K r : Nat)
    (hK : 4 ≤ K) (hr_lo : 6 ≤ r) (hr_hi : r ≤ 4 * K - 4) (hmod : r % 4 = 2) :
    r ≤ 4 * K - 6 ∧ (r - 6) / 4 ≤ K - 3 := by
  exact ⟨by omega, by omega⟩
