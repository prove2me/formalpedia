-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_247
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:16.502686+00:00
-- url     : https://prove2.me/submissions/e27ce247-4652-40e6-804a-f4afa223faa3

import Definitions.hex_f7.hex_3a.Def_RealPinwheel_FiveSixths_WitnessD8_247
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 57, witnessCheck (witnessD8_247 j) = true ∧ (witnessD8_247 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
