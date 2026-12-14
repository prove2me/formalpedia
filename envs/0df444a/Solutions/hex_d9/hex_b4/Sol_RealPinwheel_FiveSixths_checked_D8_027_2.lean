-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_027
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:07.160765+00:00
-- url     : https://prove2.me/submissions/7a47e7a6-dba8-4c9a-9f91-b56308694516

import Definitions.hex_f0.hex_d1.Def_RealPinwheel_FiveSixths_WitnessD8_027
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 5, witnessCheck (witnessD8_027 j) = true ∧ (witnessD8_027 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
