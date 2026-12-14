-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_158
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:45.12087+00:00
-- url     : https://prove2.me/submissions/b53034be-febf-45e8-aa3d-30079d416716

import Definitions.hex_56.hex_c9.Def_RealPinwheel_FiveSixths_WitnessD8_158
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 16, witnessCheck (witnessD8_158 j) = true ∧ (witnessD8_158 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
