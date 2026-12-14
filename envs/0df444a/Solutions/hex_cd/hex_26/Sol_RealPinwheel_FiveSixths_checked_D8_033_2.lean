-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_033
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:03.532428+00:00
-- url     : https://prove2.me/submissions/2796f33c-e40c-4864-b1ec-2fc239938c56

import Definitions.hex_d4.hex_7a.Def_RealPinwheel_FiveSixths_WitnessD8_033
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 5, witnessCheck (witnessD8_033 j) = true ∧ (witnessD8_033 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
