-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_012
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:13.305335+00:00
-- url     : https://prove2.me/submissions/20663464-a450-4468-a492-6ec33f78b1e6

import Definitions.hex_e9.hex_1f.Def_RealPinwheel_FiveSixths_WitnessD7_012
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 11, witnessCheck (witnessD7_012 j) = true ∧ (witnessD7_012 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
