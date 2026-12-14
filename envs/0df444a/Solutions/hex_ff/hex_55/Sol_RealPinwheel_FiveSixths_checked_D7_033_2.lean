-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_033
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:12.198644+00:00
-- url     : https://prove2.me/submissions/93f9f8b9-4afa-4639-bd43-8d639f39ed2a

import Definitions.hex_88.hex_3c.Def_RealPinwheel_FiveSixths_WitnessD7_033
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 19, witnessCheck (witnessD7_033 j) = true ∧ (witnessD7_033 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
