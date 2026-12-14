-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_075
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:54.252574+00:00
-- url     : https://prove2.me/submissions/b183a05f-f170-4af8-8d65-d8b3c7bbf13a

import Definitions.hex_b3.hex_76.Def_RealPinwheel_FiveSixths_WitnessD8_075
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 9, witnessCheck (witnessD8_075 j) = true ∧ (witnessD8_075 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
