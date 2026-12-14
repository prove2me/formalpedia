-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_150
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:45.933891+00:00
-- url     : https://prove2.me/submissions/bc9ded0e-6825-45dd-a16f-7e3c22729c9b

import Definitions.hex_d0.hex_a2.Def_RealPinwheel_FiveSixths_WitnessD8_150
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 15, witnessCheck (witnessD8_150 j) = true ∧ (witnessD8_150 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
