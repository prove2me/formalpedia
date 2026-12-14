-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_163
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:43.79367+00:00
-- url     : https://prove2.me/submissions/c8d0790f-fa8e-4ace-9ccc-03efb2cc18c4

import Definitions.hex_d1.hex_4e.Def_RealPinwheel_FiveSixths_WitnessD8_163
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 17, witnessCheck (witnessD8_163 j) = true ∧ (witnessD8_163 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
