-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_245
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:16.510605+00:00
-- url     : https://prove2.me/submissions/721caa03-03c2-4ce9-909b-7ab7491201cf

import Definitions.hex_c9.hex_e0.Def_RealPinwheel_FiveSixths_WitnessD8_245
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 48, witnessCheck (witnessD8_245 j) = true ∧ (witnessD8_245 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
