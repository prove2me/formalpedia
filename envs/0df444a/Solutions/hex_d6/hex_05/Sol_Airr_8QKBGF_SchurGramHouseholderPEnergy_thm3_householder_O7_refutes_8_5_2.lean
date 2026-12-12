-- Prove2me | solution 2 for Airr_8QKBGF.SchurGramHouseholderPEnergy.thm3_householder_O7_refutes_8_5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:00:41.353688+00:00
-- url     : https://prove2.me/submissions/e196dab7-7c2b-49cd-a47f-6a609b529f3a

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution :
    5 * 999 * 1000 + 1 * 5000 = 5000 * 1000 ∧
    4 * 12030977 * (5 - 2) * (2 * 5000 + 5 * 999) * (2 * 1000 + 5 * 1) =
      (12030977 + 2400211) * (
        5 * (2 * 5000 + 5 * 999) * (2 * 1000 + 5 * 1)
        + 5 * 999 * 5 * (5 - 2) * (2 * 1000 + 5 * 1)
        + 1 * 5 * (5 - 2) * (2 * 5000 + 5 * 999)) ∧
    (380162 : Nat) ^ 5 * 12030977 ^ 3 ≤ 2400211 ^ 3 * (10 ^ 6) ^ 5 ∧
    999 ^ 8 * (10 ^ 6) ^ 5 ≤ 76025 ^ 5 * 5000 ^ 8 ∧
    1 ^ 8 * (10 ^ 6) ^ 5 ≤ 16 ^ 5 * 1000 ^ 8 ∧
    5 * 76025 + 16 < 380162 := by
  decide
