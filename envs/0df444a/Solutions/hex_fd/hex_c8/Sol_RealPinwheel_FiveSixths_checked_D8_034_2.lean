-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_034
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:03.506042+00:00
-- url     : https://prove2.me/submissions/f0f8f60f-1e5f-4ae0-b8d4-4b1db85cf1eb

import Definitions.hex_f5.hex_bc.Def_RealPinwheel_FiveSixths_WitnessD8_034
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 5, witnessCheck (witnessD8_034 j) = true ∧ (witnessD8_034 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
