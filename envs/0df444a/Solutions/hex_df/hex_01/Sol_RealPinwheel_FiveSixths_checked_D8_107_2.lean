-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_107
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:09.085824+00:00
-- url     : https://prove2.me/submissions/c39c0934-84d8-4892-b0be-3977a84b4a9f

import Definitions.hex_ba.hex_6b.Def_RealPinwheel_FiveSixths_WitnessD8_107
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 11, witnessCheck (witnessD8_107 j) = true ∧ (witnessD8_107 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
