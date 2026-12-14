-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_044
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:11.665709+00:00
-- url     : https://prove2.me/submissions/d541efe8-9c5d-4b98-983a-ddb68f680c7f

import Definitions.hex_73.hex_59.Def_RealPinwheel_FiveSixths_WitnessD7_044
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 25, witnessCheck (witnessD7_044 j) = true ∧ (witnessD7_044 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
