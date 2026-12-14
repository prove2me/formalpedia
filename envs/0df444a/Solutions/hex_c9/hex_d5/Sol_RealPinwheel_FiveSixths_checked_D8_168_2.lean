-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_168
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:43.744574+00:00
-- url     : https://prove2.me/submissions/51083d5b-1c9b-42a6-8c5a-5754c4f76be1

import Definitions.hex_64.hex_a3.Def_RealPinwheel_FiveSixths_WitnessD8_168
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 17, witnessCheck (witnessD8_168 j) = true ∧ (witnessD8_168 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
