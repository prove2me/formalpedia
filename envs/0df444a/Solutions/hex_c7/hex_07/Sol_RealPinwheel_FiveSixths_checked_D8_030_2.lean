-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_030
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:07.146076+00:00
-- url     : https://prove2.me/submissions/34ffcd38-4953-4e8c-867b-5078ea4f6da9

import Definitions.hex_93.hex_3a.Def_RealPinwheel_FiveSixths_WitnessD8_030
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 5, witnessCheck (witnessD8_030 j) = true ∧ (witnessD8_030 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
