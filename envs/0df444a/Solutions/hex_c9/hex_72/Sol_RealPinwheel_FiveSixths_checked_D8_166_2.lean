-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_166
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:43.198213+00:00
-- url     : https://prove2.me/submissions/0d855ff3-63fc-444c-8d1a-0037d753a59b

import Definitions.hex_70.hex_20.Def_RealPinwheel_FiveSixths_WitnessD8_166
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 17, witnessCheck (witnessD8_166 j) = true ∧ (witnessD8_166 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
