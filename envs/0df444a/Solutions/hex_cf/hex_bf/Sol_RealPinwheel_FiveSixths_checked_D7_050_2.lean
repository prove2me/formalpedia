-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_050
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:11.316227+00:00
-- url     : https://prove2.me/submissions/dbda840a-51e2-4466-a51a-53b9802dec49

import Definitions.hex_8d.hex_73.Def_RealPinwheel_FiveSixths_WitnessD7_050
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 27, witnessCheck (witnessD7_050 j) = true ∧ (witnessD7_050 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
