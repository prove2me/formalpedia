-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_049
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:58.231481+00:00
-- url     : https://prove2.me/submissions/4167cc13-e298-482e-ac1d-f8cf6a4377da

import Definitions.hex_9d.hex_56.Def_RealPinwheel_FiveSixths_WitnessD8_049
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 7, witnessCheck (witnessD8_049 j) = true ∧ (witnessD8_049 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
