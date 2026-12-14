-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_072
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:53.845485+00:00
-- url     : https://prove2.me/submissions/64fec77b-faad-4009-9aec-3fba307e974b

import Definitions.hex_06.hex_48.Def_RealPinwheel_FiveSixths_WitnessD8_072
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 9, witnessCheck (witnessD8_072 j) = true ∧ (witnessD8_072 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
