-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_P9_335
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:27.609611+00:00
-- url     : https://prove2.me/submissions/1fbae5fa-9703-4489-b003-027c4f0c6fe4

import Definitions.hex_3f.hex_4e.Def_RealPinwheel_FiveSixths_WitnessP9_335
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 131, witnessCheck (witnessP9_335 j) = true ∧ (witnessP9_335 j).length ≤ 1800 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
