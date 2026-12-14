-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_042
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:02.873986+00:00
-- url     : https://prove2.me/submissions/c593a914-436a-4572-b9e9-9e5bbf073e28

import Definitions.hex_4d.hex_a5.Def_RealPinwheel_FiveSixths_WitnessD8_042
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 6, witnessCheck (witnessD8_042 j) = true ∧ (witnessD8_042 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
