-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_078
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:54.014525+00:00
-- url     : https://prove2.me/submissions/fa9cc843-f07a-448a-96c8-6b9390093dda

import Definitions.hex_74.hex_0a.Def_RealPinwheel_FiveSixths_WitnessD8_078
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 9, witnessCheck (witnessD8_078 j) = true ∧ (witnessD8_078 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
