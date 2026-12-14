-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_055
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:58.176636+00:00
-- url     : https://prove2.me/submissions/5da5dc46-3c9e-45fe-936e-d36d15fea38e

import Definitions.hex_13.hex_6a.Def_RealPinwheel_FiveSixths_WitnessD8_055
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 7, witnessCheck (witnessD8_055 j) = true ∧ (witnessD8_055 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
