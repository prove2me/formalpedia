-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_030
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:12.248073+00:00
-- url     : https://prove2.me/submissions/81223b6b-dd9f-4043-967b-49c1adca8337

import Definitions.hex_0c.hex_89.Def_RealPinwheel_FiveSixths_WitnessD7_030
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 18, witnessCheck (witnessD7_030 j) = true ∧ (witnessD7_030 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
