-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_146
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:46.018405+00:00
-- url     : https://prove2.me/submissions/67cff523-090d-40ab-820c-3cbb5ddc2f62

import Definitions.hex_d4.hex_fb.Def_RealPinwheel_FiveSixths_WitnessD8_146
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 15, witnessCheck (witnessD8_146 j) = true ∧ (witnessD8_146 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
