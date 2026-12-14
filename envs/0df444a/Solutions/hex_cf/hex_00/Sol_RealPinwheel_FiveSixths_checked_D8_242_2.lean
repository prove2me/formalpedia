-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_242
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:16.782622+00:00
-- url     : https://prove2.me/submissions/e901d633-41f2-4d0b-b218-e37708d485fe

import Definitions.hex_a7.hex_2c.Def_RealPinwheel_FiveSixths_WitnessD8_242
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 38, witnessCheck (witnessD8_242 j) = true ∧ (witnessD8_242 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
