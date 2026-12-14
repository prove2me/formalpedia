-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_151
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:46.127508+00:00
-- url     : https://prove2.me/submissions/29900265-e654-4287-8dbd-03b1c999c4d1

import Definitions.hex_67.hex_33.Def_RealPinwheel_FiveSixths_WitnessD8_151
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 15, witnessCheck (witnessD8_151 j) = true ∧ (witnessD8_151 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
