-- Prove2me | solution 5 for RealPinwheel.FiveSixths.checked_linear_D5_0002
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:54.078362+00:00
-- url     : https://prove2.me/submissions/b4759869-a942-4c49-9d1a-7af3046bbb3f

import Definitions.hex_89.hex_de.Def_RealPinwheel_FiveSixths_LinearTreeD5_0002
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : linearCoverCheck 216 codeFunctionD5 linearContextD5_0002 linearTreeD5_0002 = true := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
