-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_207
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:41.296778+00:00
-- url     : https://prove2.me/submissions/e992d07f-1270-466b-a359-815ef4746146

import Definitions.hex_8d.hex_e6.Def_RealPinwheel_FiveSixths_WitnessD8_207
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 25, witnessCheck (witnessD8_207 j) = true ∧ (witnessD8_207 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
