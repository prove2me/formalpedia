-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_174
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:43.106089+00:00
-- url     : https://prove2.me/submissions/a1eda0cb-6fa1-4a76-8a04-24d38218bddd

import Definitions.hex_bd.hex_e0.Def_RealPinwheel_FiveSixths_WitnessD8_174
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 18, witnessCheck (witnessD8_174 j) = true ∧ (witnessD8_174 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
