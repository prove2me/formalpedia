-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_028
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:53.688482+00:00
-- url     : https://prove2.me/submissions/d03464a3-ee76-43dc-9fb1-bcee6d8d0531

import Definitions.hex_6b.hex_2f.Def_RealPinwheel_FiveSixths_WitnessD8_028
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 5, witnessCheck (witnessD8_028 j) = true ∧ (witnessD8_028 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
