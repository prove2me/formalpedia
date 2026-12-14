-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_001
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:13.755976+00:00
-- url     : https://prove2.me/submissions/1438cf96-ef59-4c33-9e11-bf1163d2c021

import Definitions.hex_3b.hex_a2.Def_RealPinwheel_FiveSixths_WitnessD8_001
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 1, witnessCheck (witnessD8_001 j) = true ∧ (witnessD8_001 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
