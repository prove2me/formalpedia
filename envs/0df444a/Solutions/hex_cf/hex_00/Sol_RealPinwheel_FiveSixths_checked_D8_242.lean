-- Prove2me | solution 1 for RealPinwheel.FiveSixths.checked_D8_242
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-18T07:30:57.076352+00:00
-- url     : https://prove2.me/submissions/1435e1d0-eec8-41a7-8768-dcdb3e44dea8

import Definitions.hex_a7.hex_2c.Def_RealPinwheel_FiveSixths_WitnessD8_242
open RealPinwheel.FiveSixths
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem solution : ∀ j : Fin 38, witnessCheck (witnessD8_242 j) = true ∧ (witnessD8_242 j).length ≤ 608 := by
  intro j
  fin_cases j <;> decide +kernel
