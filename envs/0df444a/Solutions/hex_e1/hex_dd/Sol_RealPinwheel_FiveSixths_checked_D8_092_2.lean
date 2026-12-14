-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_092
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:10.031791+00:00
-- url     : https://prove2.me/submissions/fd405186-8519-4b7a-8651-74a4cdc58b5d

import Definitions.hex_80.hex_e8.Def_RealPinwheel_FiveSixths_WitnessD8_092
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 10, witnessCheck (witnessD8_092 j) = true ∧ (witnessD8_092 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
