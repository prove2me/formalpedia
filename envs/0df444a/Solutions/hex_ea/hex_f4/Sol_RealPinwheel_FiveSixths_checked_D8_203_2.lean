-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_203
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:45.813187+00:00
-- url     : https://prove2.me/submissions/7a686a89-5172-4eb3-b2dc-25cd4b2c20f8

import Definitions.hex_08.hex_67.Def_RealPinwheel_FiveSixths_WitnessD8_203
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 23, witnessCheck (witnessD8_203 j) = true ∧ (witnessD8_203 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
