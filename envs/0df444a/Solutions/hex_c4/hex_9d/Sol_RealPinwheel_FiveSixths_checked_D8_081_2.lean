-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_081
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:53.822619+00:00
-- url     : https://prove2.me/submissions/b26458a2-932c-4e89-a3ba-b83ec914997e

import Definitions.hex_e6.hex_46.Def_RealPinwheel_FiveSixths_WitnessD8_081
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 9, witnessCheck (witnessD8_081 j) = true ∧ (witnessD8_081 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
