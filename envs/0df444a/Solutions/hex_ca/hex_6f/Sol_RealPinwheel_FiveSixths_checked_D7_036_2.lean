-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_036
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:12.062684+00:00
-- url     : https://prove2.me/submissions/a56822d6-da0f-4134-98b6-08dc774d9a1a

import Definitions.hex_01.hex_c5.Def_RealPinwheel_FiveSixths_WitnessD7_036
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 20, witnessCheck (witnessD7_036 j) = true ∧ (witnessD7_036 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
