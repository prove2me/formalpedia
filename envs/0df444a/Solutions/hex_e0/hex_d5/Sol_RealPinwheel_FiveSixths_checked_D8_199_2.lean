-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_199
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:00.795346+00:00
-- url     : https://prove2.me/submissions/d8eddd42-9cb8-4dd3-9daa-3960b4aec882

import Definitions.hex_fa.hex_40.Def_RealPinwheel_FiveSixths_WitnessD8_199
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 22, witnessCheck (witnessD8_199 j) = true ∧ (witnessD8_199 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
