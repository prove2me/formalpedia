-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_155
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:45.693784+00:00
-- url     : https://prove2.me/submissions/7b134096-0640-422c-9113-668d36ef622e

import Definitions.hex_0c.hex_6b.Def_RealPinwheel_FiveSixths_WitnessD8_155
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 16, witnessCheck (witnessD8_155 j) = true ∧ (witnessD8_155 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
