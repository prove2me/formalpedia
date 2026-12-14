-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_017
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:03.011372+00:00
-- url     : https://prove2.me/submissions/f4122381-da53-4bc6-9141-55c658081c6c

import Definitions.hex_c5.hex_8b.Def_RealPinwheel_FiveSixths_WitnessD8_017
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 4, witnessCheck (witnessD8_017 j) = true ∧ (witnessD8_017 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
