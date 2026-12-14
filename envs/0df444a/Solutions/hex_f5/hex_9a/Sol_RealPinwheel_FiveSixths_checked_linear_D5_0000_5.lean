-- Prove2me | solution 5 for RealPinwheel.FiveSixths.checked_linear_D5_0000
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:53.840479+00:00
-- url     : https://prove2.me/submissions/1b74e61a-a513-496d-bd1d-cea1166337c7

import Definitions.hex_49.hex_95.Def_RealPinwheel_FiveSixths_LinearTreeD5_0000
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : linearCoverCheck 216 codeFunctionD5 linearContextD5_0000 linearTreeD5_0000 = true := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
