-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_linear_D5_0002
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:16:47.440191+00:00
-- url     : https://prove2.me/submissions/f99ebd95-37d9-4e01-b177-06c8ed8ce066

import Definitions.hex_89.hex_de.Def_RealPinwheel_FiveSixths_LinearTreeD5_0002
open RealPinwheel.FiveSixths
theorem solution : linearCoverCheck 216 codeFunctionD5 linearContextD5_0002 linearTreeD5_0002 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
