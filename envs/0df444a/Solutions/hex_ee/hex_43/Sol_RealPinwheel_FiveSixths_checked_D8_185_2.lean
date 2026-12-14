-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_185
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:42.016485+00:00
-- url     : https://prove2.me/submissions/472fc9bf-4ff0-46da-9e52-79ba5346e5d9

import Definitions.hex_bc.hex_4a.Def_RealPinwheel_FiveSixths_WitnessD8_185
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 20, witnessCheck (witnessD8_185 j) = true ∧ (witnessD8_185 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
