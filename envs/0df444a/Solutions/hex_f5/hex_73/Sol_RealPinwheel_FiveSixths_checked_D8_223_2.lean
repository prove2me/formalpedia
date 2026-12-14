-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_223
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:19.819572+00:00
-- url     : https://prove2.me/submissions/90811a33-df96-4234-97d0-d320790baca3

import Definitions.hex_08.hex_48.Def_RealPinwheel_FiveSixths_WitnessD8_223
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 27, witnessCheck (witnessD8_223 j) = true ∧ (witnessD8_223 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
