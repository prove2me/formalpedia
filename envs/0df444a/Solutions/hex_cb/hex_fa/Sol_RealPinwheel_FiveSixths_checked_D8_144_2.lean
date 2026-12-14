-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_144
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:46.587961+00:00
-- url     : https://prove2.me/submissions/076fcbeb-7726-4e45-b712-7d8e2da20db1

import Definitions.hex_a3.hex_46.Def_RealPinwheel_FiveSixths_WitnessD8_144
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 15, witnessCheck (witnessD8_144 j) = true ∧ (witnessD8_144 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
