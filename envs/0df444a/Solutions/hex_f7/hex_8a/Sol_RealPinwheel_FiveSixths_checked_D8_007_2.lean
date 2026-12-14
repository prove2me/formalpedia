-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_007
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:11.050709+00:00
-- url     : https://prove2.me/submissions/df807814-a7bf-4f95-87c5-9ea3fc6e2ab1

import Definitions.hex_3a.hex_be.Def_RealPinwheel_FiveSixths_WitnessD8_007
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 2, witnessCheck (witnessD8_007 j) = true ∧ (witnessD8_007 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
