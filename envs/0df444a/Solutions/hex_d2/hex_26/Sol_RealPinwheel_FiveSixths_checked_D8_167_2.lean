-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_167
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:43.668756+00:00
-- url     : https://prove2.me/submissions/02ba1aea-38e4-475a-8d8d-4f8e2af3bcb5

import Definitions.hex_e2.hex_95.Def_RealPinwheel_FiveSixths_WitnessD8_167
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 17, witnessCheck (witnessD8_167 j) = true ∧ (witnessD8_167 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
