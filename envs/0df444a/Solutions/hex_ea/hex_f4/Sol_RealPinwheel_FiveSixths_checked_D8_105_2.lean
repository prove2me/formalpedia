-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_105
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:09.111485+00:00
-- url     : https://prove2.me/submissions/4d5ab4c6-305c-42f0-9adb-567d7a77459a

import Definitions.hex_5c.hex_0b.Def_RealPinwheel_FiveSixths_WitnessD8_105
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 11, witnessCheck (witnessD8_105 j) = true ∧ (witnessD8_105 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
