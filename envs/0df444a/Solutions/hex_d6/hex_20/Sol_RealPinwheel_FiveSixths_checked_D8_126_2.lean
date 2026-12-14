-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_126
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:48.449478+00:00
-- url     : https://prove2.me/submissions/a2fcb4b4-3144-432c-ac6b-dcc99b5ce48c

import Definitions.hex_60.hex_e9.Def_RealPinwheel_FiveSixths_WitnessD8_126
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 13, witnessCheck (witnessD8_126 j) = true ∧ (witnessD8_126 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
