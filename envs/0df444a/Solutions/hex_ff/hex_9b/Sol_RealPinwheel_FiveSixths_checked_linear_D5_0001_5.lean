-- Prove2me | solution 5 for RealPinwheel.FiveSixths.checked_linear_D5_0001
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:53.623482+00:00
-- url     : https://prove2.me/submissions/74022788-b5f8-4b92-8b93-41fbe268f2c9

import Definitions.hex_ce.hex_ff.Def_RealPinwheel_FiveSixths_LinearTreeD5_0001
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : linearCoverCheck 216 codeFunctionD5 linearContextD5_0001 linearTreeD5_0001 = true := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
