-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_linear_D5_0001
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:16:47.299044+00:00
-- url     : https://prove2.me/submissions/daabfae6-43c7-464d-927f-6956fe4bc387

import Definitions.hex_ce.hex_ff.Def_RealPinwheel_FiveSixths_LinearTreeD5_0001
open RealPinwheel.FiveSixths
theorem solution : linearCoverCheck 216 codeFunctionD5 linearContextD5_0001 linearTreeD5_0001 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
