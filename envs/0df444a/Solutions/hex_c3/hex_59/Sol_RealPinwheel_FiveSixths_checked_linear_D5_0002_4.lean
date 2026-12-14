-- Prove2me | solution 4 for RealPinwheel.FiveSixths.checked_linear_D5_0002
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:17:26.168831+00:00
-- url     : https://prove2.me/submissions/137c972f-f988-4cf7-8e46-6d5e2c001c80

import Definitions.hex_89.hex_de.Def_RealPinwheel_FiveSixths_LinearTreeD5_0002
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : linearCoverCheck 216 codeFunctionD5 linearContextD5_0002 linearTreeD5_0002 = true := by
  first | rfl | decide
