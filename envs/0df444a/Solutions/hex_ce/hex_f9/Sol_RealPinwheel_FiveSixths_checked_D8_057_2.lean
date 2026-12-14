-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_057
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:57.892592+00:00
-- url     : https://prove2.me/submissions/04996282-8032-4924-9019-a93293facc01

import Definitions.hex_a1.hex_f6.Def_RealPinwheel_FiveSixths_WitnessD8_057
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 7, witnessCheck (witnessD8_057 j) = true ∧ (witnessD8_057 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
