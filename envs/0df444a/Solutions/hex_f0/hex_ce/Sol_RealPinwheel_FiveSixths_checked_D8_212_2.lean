-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_212
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:41.20248+00:00
-- url     : https://prove2.me/submissions/29f19d9b-2a2f-4a7f-a1f8-e29d5458d8c6

import Definitions.hex_d4.hex_f9.Def_RealPinwheel_FiveSixths_WitnessD8_212
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 25, witnessCheck (witnessD8_212 j) = true ∧ (witnessD8_212 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
