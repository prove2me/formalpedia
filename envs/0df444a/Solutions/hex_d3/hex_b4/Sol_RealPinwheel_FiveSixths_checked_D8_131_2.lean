-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_131
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:48.391509+00:00
-- url     : https://prove2.me/submissions/b58ccd3d-027f-44a3-a505-dbdd7c9c03bf

import Definitions.hex_4a.hex_8f.Def_RealPinwheel_FiveSixths_WitnessD8_131
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 13, witnessCheck (witnessD8_131 j) = true ∧ (witnessD8_131 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
