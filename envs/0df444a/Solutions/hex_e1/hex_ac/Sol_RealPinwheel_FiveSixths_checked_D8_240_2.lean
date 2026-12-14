-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_240
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:16.836593+00:00
-- url     : https://prove2.me/submissions/59e47bcf-3041-4b71-88ac-392441798b5f

import Definitions.hex_c7.hex_cf.Def_RealPinwheel_FiveSixths_WitnessD8_240
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 36, witnessCheck (witnessD8_240 j) = true ∧ (witnessD8_240 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
