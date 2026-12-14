-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_029
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:12.490453+00:00
-- url     : https://prove2.me/submissions/39644bab-08be-4113-b14e-e0d85138c6fc

import Definitions.hex_6a.hex_68.Def_RealPinwheel_FiveSixths_WitnessD7_029
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 18, witnessCheck (witnessD7_029 j) = true ∧ (witnessD7_029 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
