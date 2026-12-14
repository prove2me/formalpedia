-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_048
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:58.193786+00:00
-- url     : https://prove2.me/submissions/2fbcc5f4-a5ee-4146-84c7-c72dd7ab53c3

import Definitions.hex_4a.hex_55.Def_RealPinwheel_FiveSixths_WitnessD8_048
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 7, witnessCheck (witnessD8_048 j) = true ∧ (witnessD8_048 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
