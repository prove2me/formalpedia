-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_062
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:10.548361+00:00
-- url     : https://prove2.me/submissions/2ec29e05-a11e-462d-b2c3-abee64f19511

import Definitions.hex_f2.hex_db.Def_RealPinwheel_FiveSixths_WitnessD7_062
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 35, witnessCheck (witnessD7_062 j) = true ∧ (witnessD7_062 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
