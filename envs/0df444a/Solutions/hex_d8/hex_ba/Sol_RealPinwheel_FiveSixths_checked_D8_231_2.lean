-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_231
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:17.709104+00:00
-- url     : https://prove2.me/submissions/fe231939-45cc-4da7-8b66-4f6870de5d86

import Definitions.hex_7e.hex_e8.Def_RealPinwheel_FiveSixths_WitnessD8_231
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 31, witnessCheck (witnessD8_231 j) = true ∧ (witnessD8_231 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
