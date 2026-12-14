-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_055
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:10.873723+00:00
-- url     : https://prove2.me/submissions/00ef35e1-2bd4-4eae-875e-3bfa2d75b44f

import Definitions.hex_eb.hex_ef.Def_RealPinwheel_FiveSixths_WitnessD7_055
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 29, witnessCheck (witnessD7_055 j) = true ∧ (witnessD7_055 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
