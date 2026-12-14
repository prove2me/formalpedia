-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D6_015
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:07.085808+00:00
-- url     : https://prove2.me/submissions/3502a5b6-e1f9-4711-b00b-80e12d900fc1

import Definitions.hex_c5.hex_61.Def_RealPinwheel_FiveSixths_WitnessD6_015
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 57, witnessCheck (witnessD6_015 j) = true ∧ (witnessD6_015 j).length ≤ 64 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
