-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_161
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:44.998196+00:00
-- url     : https://prove2.me/submissions/2be97ef7-124e-422f-80b8-0aa760c373d9

import Definitions.hex_71.hex_af.Def_RealPinwheel_FiveSixths_WitnessD8_161
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 17, witnessCheck (witnessD8_161 j) = true ∧ (witnessD8_161 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
