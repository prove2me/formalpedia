-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_121
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:49.205704+00:00
-- url     : https://prove2.me/submissions/f72c6e84-c78b-45b3-a923-5de108fd8da9

import Definitions.hex_39.hex_06.Def_RealPinwheel_FiveSixths_WitnessD8_121
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 13, witnessCheck (witnessD8_121 j) = true ∧ (witnessD8_121 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
