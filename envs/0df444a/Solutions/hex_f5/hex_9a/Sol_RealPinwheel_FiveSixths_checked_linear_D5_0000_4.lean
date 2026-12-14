-- Prove2me | solution 4 for RealPinwheel.FiveSixths.checked_linear_D5_0000
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:17:25.560724+00:00
-- url     : https://prove2.me/submissions/0a8cee4b-b1c4-4c0c-af76-0e8736644856

import Definitions.hex_49.hex_95.Def_RealPinwheel_FiveSixths_LinearTreeD5_0000
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : linearCoverCheck 216 codeFunctionD5 linearContextD5_0000 linearTreeD5_0000 = true := by
  first | rfl | decide
