-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_141
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:47.138595+00:00
-- url     : https://prove2.me/submissions/ee3c567c-eb87-4763-86c7-e17bea44f696

import Definitions.hex_f0.hex_91.Def_RealPinwheel_FiveSixths_WitnessD8_141
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 15, witnessCheck (witnessD8_141 j) = true ∧ (witnessD8_141 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
