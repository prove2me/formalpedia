-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_100
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:09.105003+00:00
-- url     : https://prove2.me/submissions/d05df766-65a3-408b-9672-3634483ea875

import Definitions.hex_dc.hex_70.Def_RealPinwheel_FiveSixths_WitnessD8_100
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 11, witnessCheck (witnessD8_100 j) = true ∧ (witnessD8_100 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
