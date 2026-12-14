-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_140
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:47.042642+00:00
-- url     : https://prove2.me/submissions/78f9f630-5c66-4cc7-8762-f51df8a9f18b

import Definitions.hex_62.hex_34.Def_RealPinwheel_FiveSixths_WitnessD8_140
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 14, witnessCheck (witnessD8_140 j) = true ∧ (witnessD8_140 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
