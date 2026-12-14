-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_065
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:57.793106+00:00
-- url     : https://prove2.me/submissions/2cf4181a-38c1-4139-b9d9-397e944484d2

import Definitions.hex_53.hex_b5.Def_RealPinwheel_FiveSixths_WitnessD8_065
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 8, witnessCheck (witnessD8_065 j) = true ∧ (witnessD8_065 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
