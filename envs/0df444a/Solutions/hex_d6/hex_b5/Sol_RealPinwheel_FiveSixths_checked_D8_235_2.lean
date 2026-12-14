-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_235
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:17.238999+00:00
-- url     : https://prove2.me/submissions/e5b13c72-de24-4b37-ac2c-e2926c62cbec

import Definitions.hex_65.hex_07.Def_RealPinwheel_FiveSixths_WitnessD8_235
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 33, witnessCheck (witnessD8_235 j) = true ∧ (witnessD8_235 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
