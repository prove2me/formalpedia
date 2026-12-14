-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_066
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:09.655097+00:00
-- url     : https://prove2.me/submissions/040b250b-9e79-482a-82c4-c46ffa77c5f3

import Definitions.hex_a8.hex_95.Def_RealPinwheel_FiveSixths_WitnessD7_066
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 40, witnessCheck (witnessD7_066 j) = true ∧ (witnessD7_066 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
