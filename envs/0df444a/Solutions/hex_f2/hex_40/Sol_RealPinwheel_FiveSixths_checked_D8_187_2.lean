-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_187
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:42.514651+00:00
-- url     : https://prove2.me/submissions/9d88de9a-d0ef-4e4f-a554-99f7e2213131

import Definitions.hex_77.hex_84.Def_RealPinwheel_FiveSixths_WitnessD8_187
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 20, witnessCheck (witnessD8_187 j) = true ∧ (witnessD8_187 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
