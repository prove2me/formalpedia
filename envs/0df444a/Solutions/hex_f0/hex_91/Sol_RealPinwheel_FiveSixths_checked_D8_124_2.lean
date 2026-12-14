-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_124
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:48.644631+00:00
-- url     : https://prove2.me/submissions/d63be191-e279-437d-b24a-073ef2953be6

import Definitions.hex_6d.hex_c8.Def_RealPinwheel_FiveSixths_WitnessD8_124
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 13, witnessCheck (witnessD8_124 j) = true ∧ (witnessD8_124 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
