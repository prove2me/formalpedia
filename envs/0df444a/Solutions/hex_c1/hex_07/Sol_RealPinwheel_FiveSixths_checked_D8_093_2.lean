-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_093
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:10.041135+00:00
-- url     : https://prove2.me/submissions/e3439fae-6220-43eb-bf22-2acdddb3b9a2

import Definitions.hex_ce.hex_93.Def_RealPinwheel_FiveSixths_WitnessD8_093
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 10, witnessCheck (witnessD8_093 j) = true ∧ (witnessD8_093 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
