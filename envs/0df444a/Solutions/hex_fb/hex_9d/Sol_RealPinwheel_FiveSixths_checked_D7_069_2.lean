-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_069
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:09.035666+00:00
-- url     : https://prove2.me/submissions/f846d597-0520-4590-b014-9cf617f05811

import Definitions.hex_ad.hex_6b.Def_RealPinwheel_FiveSixths_WitnessD7_069
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 49, witnessCheck (witnessD7_069 j) = true ∧ (witnessD7_069 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
