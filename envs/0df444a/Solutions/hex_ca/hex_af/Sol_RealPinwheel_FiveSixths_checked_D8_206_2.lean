-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_206
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:41.325664+00:00
-- url     : https://prove2.me/submissions/6a858abd-bcc1-491f-8c31-c5a91a25a9ba

import Definitions.hex_70.hex_80.Def_RealPinwheel_FiveSixths_WitnessD8_206
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 24, witnessCheck (witnessD8_206 j) = true ∧ (witnessD8_206 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
