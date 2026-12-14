-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_063
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:10.345989+00:00
-- url     : https://prove2.me/submissions/c9431f95-d43d-45fc-9de6-2546b6ef406a

import Definitions.hex_14.hex_11.Def_RealPinwheel_FiveSixths_WitnessD7_063
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 35, witnessCheck (witnessD7_063 j) = true ∧ (witnessD7_063 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
