-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_032
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:02.879024+00:00
-- url     : https://prove2.me/submissions/50b97a92-3fdb-4b3e-bf55-a6bee5542aac

import Definitions.hex_0e.hex_be.Def_RealPinwheel_FiveSixths_WitnessD8_032
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 5, witnessCheck (witnessD8_032 j) = true ∧ (witnessD8_032 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
