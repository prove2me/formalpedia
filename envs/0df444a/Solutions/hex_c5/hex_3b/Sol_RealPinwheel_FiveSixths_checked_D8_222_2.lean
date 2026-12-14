-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_222
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:19.869035+00:00
-- url     : https://prove2.me/submissions/6e9269e0-53c2-40e4-b665-eba7ebe23b0a

import Definitions.hex_b2.hex_ea.Def_RealPinwheel_FiveSixths_WitnessD8_222
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 27, witnessCheck (witnessD8_222 j) = true ∧ (witnessD8_222 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
