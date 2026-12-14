-- Prove2me | solution 4 for RealPinwheel.FiveSixths.checked_linear_D5_0003
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:17:25.483108+00:00
-- url     : https://prove2.me/submissions/9f834428-1561-44a5-a327-4479a5fa53c3

import Definitions.hex_04.hex_ff.Def_RealPinwheel_FiveSixths_LinearTreeD5_0003
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : linearCoverCheck 216 codeFunctionD5 linearContextD5_0003 linearTreeD5_0003 = true := by
  first | rfl | decide
