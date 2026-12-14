-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_198
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:48.502066+00:00
-- url     : https://prove2.me/submissions/1ce764a8-9d93-435a-8378-345ae6c4734b

import Definitions.hex_0c.hex_2a.Def_RealPinwheel_FiveSixths_WitnessD8_198
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 22, witnessCheck (witnessD8_198 j) = true ∧ (witnessD8_198 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
