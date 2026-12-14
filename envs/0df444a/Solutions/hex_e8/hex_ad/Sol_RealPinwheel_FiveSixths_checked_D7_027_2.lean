-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_027
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:12.73659+00:00
-- url     : https://prove2.me/submissions/597cbc32-4175-4822-907a-52c5cf38ff51

import Definitions.hex_99.hex_9b.Def_RealPinwheel_FiveSixths_WitnessD7_027
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 17, witnessCheck (witnessD7_027 j) = true ∧ (witnessD7_027 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
