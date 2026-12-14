-- Prove2me | solution 4 for RealPinwheel.FiveSixths.checked_linear_D5_0001
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:17:25.525705+00:00
-- url     : https://prove2.me/submissions/c7245a10-84aa-4d97-ad5e-b1d1c5ddb26d

import Definitions.hex_ce.hex_ff.Def_RealPinwheel_FiveSixths_LinearTreeD5_0001
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : linearCoverCheck 216 codeFunctionD5 linearContextD5_0001 linearTreeD5_0001 = true := by
  first | rfl | decide
