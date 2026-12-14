-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_039
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:03.017613+00:00
-- url     : https://prove2.me/submissions/47dd2f07-1c2b-49eb-9483-e21f59c09cbc

import Definitions.hex_c0.hex_d2.Def_RealPinwheel_FiveSixths_WitnessD8_039
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 6, witnessCheck (witnessD8_039 j) = true ∧ (witnessD8_039 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
