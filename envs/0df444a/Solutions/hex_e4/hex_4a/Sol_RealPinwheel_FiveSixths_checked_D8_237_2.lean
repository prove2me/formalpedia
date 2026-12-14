-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_237
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:16.736939+00:00
-- url     : https://prove2.me/submissions/d93a9bbb-2ae9-45fb-bd3d-6a4efc107497

import Definitions.hex_a6.hex_b2.Def_RealPinwheel_FiveSixths_WitnessD8_237
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 34, witnessCheck (witnessD8_237 j) = true ∧ (witnessD8_237 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
