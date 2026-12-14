-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D6_016
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:10.614+00:00
-- url     : https://prove2.me/submissions/98d08a89-be31-4242-82fe-dd6ffe3d7a78

import Definitions.hex_df.hex_10.Def_RealPinwheel_FiveSixths_WitnessD6_016
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 65, witnessCheck (witnessD6_016 j) = true ∧ (witnessD6_016 j).length ≤ 64 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
