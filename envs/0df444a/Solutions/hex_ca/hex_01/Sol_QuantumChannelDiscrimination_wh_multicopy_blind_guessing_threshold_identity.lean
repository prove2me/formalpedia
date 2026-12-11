-- Prove2me | solution 1 for QuantumChannelDiscrimination.wh_multicopy_blind_guessing_threshold_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:09:23.578987+00:00
-- url     : https://prove2.me/submissions/23b4c004-b313-4c31-aeb9-48fa7197ffb5

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem solution (a b : Int) :
    b * ((a + b) - 2 * a) = b * (a + b) - 2 * b * a := by
  rw [Int.mul_sub]
  have h1 : b * (2 * a) = 2 * b * a := by ac_rfl
  rw [h1]
