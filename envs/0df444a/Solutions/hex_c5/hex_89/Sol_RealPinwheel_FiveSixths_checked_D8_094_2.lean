-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_094
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:09.689801+00:00
-- url     : https://prove2.me/submissions/f6b032a0-766e-40b2-aea8-65a9657747c7

import Definitions.hex_5a.hex_bb.Def_RealPinwheel_FiveSixths_WitnessD8_094
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 10, witnessCheck (witnessD8_094 j) = true ∧ (witnessD8_094 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
