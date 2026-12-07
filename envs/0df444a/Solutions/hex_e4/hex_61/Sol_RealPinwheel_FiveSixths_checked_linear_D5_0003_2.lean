-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_linear_D5_0003
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:16:47.302457+00:00
-- url     : https://prove2.me/submissions/152019d5-c300-4387-b3a9-275cd4400ace

import Definitions.hex_04.hex_ff.Def_RealPinwheel_FiveSixths_LinearTreeD5_0003
open RealPinwheel.FiveSixths
theorem solution : linearCoverCheck 216 codeFunctionD5 linearContextD5_0003 linearTreeD5_0003 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
