-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D5_001
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:16.471881+00:00
-- url     : https://prove2.me/submissions/4a3ffe96-bdf9-4e65-a432-d1bcb13bd0df

import Definitions.hex_52.hex_ef.Def_RealPinwheel_FiveSixths_WitnessD5_001
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 50, witnessCheck (witnessD5_001 j) = true ∧ (witnessD5_001 j).length ≤ 32 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
