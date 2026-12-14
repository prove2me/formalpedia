-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D6_004
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:13.793705+00:00
-- url     : https://prove2.me/submissions/fb4c31e5-2b39-4bbe-b272-183e641c240a

import Definitions.hex_29.hex_01.Def_RealPinwheel_FiveSixths_WitnessD6_004
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 26, witnessCheck (witnessD6_004 j) = true ∧ (witnessD6_004 j).length ≤ 64 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
