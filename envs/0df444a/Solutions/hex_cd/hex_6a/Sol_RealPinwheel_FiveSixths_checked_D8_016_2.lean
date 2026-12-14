-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_016
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:10.599482+00:00
-- url     : https://prove2.me/submissions/1e957d90-6115-4f67-a069-5d2a6956852f

import Definitions.hex_ea.hex_49.Def_RealPinwheel_FiveSixths_WitnessD8_016
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 4, witnessCheck (witnessD8_016 j) = true ∧ (witnessD8_016 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
