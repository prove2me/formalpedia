-- Prove2me | solution 1 for RealPinwheel.FiveSixths.checked_D8_032
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-18T04:48:24.240241+00:00
-- url     : https://prove2.me/submissions/6ca18c07-efe9-4683-a0dc-619bbd6cd3e4

import Definitions.hex_0e.hex_be.Def_RealPinwheel_FiveSixths_WitnessD8_032
open RealPinwheel.FiveSixths
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem solution : ∀ j : Fin 5, witnessCheck (witnessD8_032 j) = true ∧ (witnessD8_032 j).length ≤ 608 := by
  intro j
  fin_cases j <;> decide +kernel
