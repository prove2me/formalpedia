-- Prove2me | solution 1 for RealPinwheel.FiveSixths.checked_P9_227
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-18T08:44:37.533128+00:00
-- url     : https://prove2.me/submissions/9c1afc51-5791-40b8-b569-afb2a1a53cd9

import Definitions.hex_0a.hex_19.Def_RealPinwheel_FiveSixths_WitnessP9_227
open RealPinwheel.FiveSixths
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem solution : ∀ j : Fin 27, witnessCheck (witnessP9_227 j) = true ∧ (witnessP9_227 j).length ≤ 1800 := by
  intro j
  fin_cases j <;> decide +kernel
