-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_068
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:09.758407+00:00
-- url     : https://prove2.me/submissions/5f61c5fa-6a6d-4686-9f89-dfa5f3fdd275

import Definitions.hex_bb.hex_f3.Def_RealPinwheel_FiveSixths_WitnessD7_068
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 46, witnessCheck (witnessD7_068 j) = true ∧ (witnessD7_068 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
