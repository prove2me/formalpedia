-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_190
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:41.945943+00:00
-- url     : https://prove2.me/submissions/5417c5bc-7295-4cbe-9370-0dc9b77933a2

import Definitions.hex_63.hex_b6.Def_RealPinwheel_FiveSixths_WitnessD8_190
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 20, witnessCheck (witnessD8_190 j) = true ∧ (witnessD8_190 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
