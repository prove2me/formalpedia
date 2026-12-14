-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_143
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:46.634532+00:00
-- url     : https://prove2.me/submissions/8c6c4978-f02d-4b92-8e9b-19a211b90095

import Definitions.hex_51.hex_67.Def_RealPinwheel_FiveSixths_WitnessD8_143
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 15, witnessCheck (witnessD8_143 j) = true ∧ (witnessD8_143 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
