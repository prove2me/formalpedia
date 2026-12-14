-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_104
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:09.012327+00:00
-- url     : https://prove2.me/submissions/fdda3a9f-bd1b-4411-a946-04c12cefefa0

import Definitions.hex_fd.hex_ed.Def_RealPinwheel_FiveSixths_WitnessD8_104
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 11, witnessCheck (witnessD8_104 j) = true ∧ (witnessD8_104 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
