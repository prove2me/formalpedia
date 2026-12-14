-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_229
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:19.509485+00:00
-- url     : https://prove2.me/submissions/d7e60993-dac6-449b-96c8-b70bc49d595f

import Definitions.hex_12.hex_48.Def_RealPinwheel_FiveSixths_WitnessD8_229
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 29, witnessCheck (witnessD8_229 j) = true ∧ (witnessD8_229 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
