-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_164
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:44.083981+00:00
-- url     : https://prove2.me/submissions/dff0749a-f8de-4282-817d-cc68eeb8fe90

import Definitions.hex_12.hex_61.Def_RealPinwheel_FiveSixths_WitnessD8_164
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 17, witnessCheck (witnessD8_164 j) = true ∧ (witnessD8_164 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
