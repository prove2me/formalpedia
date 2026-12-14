-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_054
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:02.872075+00:00
-- url     : https://prove2.me/submissions/11c51fed-86b6-436b-98aa-9126505e2297

import Definitions.hex_32.hex_6b.Def_RealPinwheel_FiveSixths_WitnessD8_054
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 7, witnessCheck (witnessD8_054 j) = true ∧ (witnessD8_054 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
