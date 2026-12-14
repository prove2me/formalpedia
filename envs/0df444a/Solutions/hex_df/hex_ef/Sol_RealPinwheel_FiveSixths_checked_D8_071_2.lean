-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_071
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:31.914757+00:00
-- url     : https://prove2.me/submissions/277ef408-b480-49a1-a596-dec96689aecd

import Definitions.hex_0d.hex_7a.Def_RealPinwheel_FiveSixths_WitnessD8_071
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 9, witnessCheck (witnessD8_071 j) = true ∧ (witnessD8_071 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
