-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_241
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:16.848155+00:00
-- url     : https://prove2.me/submissions/5dcaf808-49ce-4f24-a10f-02db3e61c537

import Definitions.hex_97.hex_8f.Def_RealPinwheel_FiveSixths_WitnessD8_241
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 38, witnessCheck (witnessD8_241 j) = true ∧ (witnessD8_241 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
