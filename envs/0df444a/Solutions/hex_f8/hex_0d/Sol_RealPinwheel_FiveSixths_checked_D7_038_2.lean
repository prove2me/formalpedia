-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_038
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:11.996672+00:00
-- url     : https://prove2.me/submissions/d048e29b-6cc5-451b-964e-4fde7d5375cd

import Definitions.hex_3f.hex_dc.Def_RealPinwheel_FiveSixths_WitnessD7_038
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 22, witnessCheck (witnessD7_038 j) = true ∧ (witnessD7_038 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
