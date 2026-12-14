-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_111
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:08.913577+00:00
-- url     : https://prove2.me/submissions/45c8358e-9ebb-4644-ae22-be110d4a325c

import Definitions.hex_df.hex_61.Def_RealPinwheel_FiveSixths_WitnessD8_111
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 12, witnessCheck (witnessD8_111 j) = true ∧ (witnessD8_111 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
