-- Prove2me | solution 1 for RealPinwheel.FiveSixths.checked_D8_212
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-18T07:02:27.264006+00:00
-- url     : https://prove2.me/submissions/1d3c3f61-2efa-4026-907c-108d49769640

import Definitions.hex_d4.hex_f9.Def_RealPinwheel_FiveSixths_WitnessD8_212
open RealPinwheel.FiveSixths
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem solution : ∀ j : Fin 25, witnessCheck (witnessD8_212 j) = true ∧ (witnessD8_212 j).length ≤ 608 := by
  intro j
  fin_cases j <;> decide +kernel
