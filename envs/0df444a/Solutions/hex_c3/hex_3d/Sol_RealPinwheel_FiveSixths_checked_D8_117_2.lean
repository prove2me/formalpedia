-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_117
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:49.653162+00:00
-- url     : https://prove2.me/submissions/845686ac-9c86-41ce-8ab6-0829b55f4759

import Definitions.hex_47.hex_36.Def_RealPinwheel_FiveSixths_WitnessD8_117
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 12, witnessCheck (witnessD8_117 j) = true ∧ (witnessD8_117 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
