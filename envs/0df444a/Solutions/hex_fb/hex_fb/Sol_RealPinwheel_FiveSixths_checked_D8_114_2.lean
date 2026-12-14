-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_114
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:50.50255+00:00
-- url     : https://prove2.me/submissions/74000754-5743-4468-a9ed-65ff0cc34f68

import Definitions.hex_2d.hex_49.Def_RealPinwheel_FiveSixths_WitnessD8_114
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 12, witnessCheck (witnessD8_114 j) = true ∧ (witnessD8_114 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
