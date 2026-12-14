-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_210
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:00.752073+00:00
-- url     : https://prove2.me/submissions/43011e7b-9079-4f5a-84f2-5cd8d69d1d2f

import Definitions.hex_57.hex_dd.Def_RealPinwheel_FiveSixths_WitnessD8_210
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 25, witnessCheck (witnessD8_210 j) = true ∧ (witnessD8_210 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
