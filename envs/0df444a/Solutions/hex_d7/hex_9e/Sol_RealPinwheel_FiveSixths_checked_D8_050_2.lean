-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_050
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:58.733622+00:00
-- url     : https://prove2.me/submissions/0f2a69c5-7ce3-441c-b81b-8152f4ff673a

import Definitions.hex_9b.hex_e3.Def_RealPinwheel_FiveSixths_WitnessD8_050
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 7, witnessCheck (witnessD8_050 j) = true ∧ (witnessD8_050 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
