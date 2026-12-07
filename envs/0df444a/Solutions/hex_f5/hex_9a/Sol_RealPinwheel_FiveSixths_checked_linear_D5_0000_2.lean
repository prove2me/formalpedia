-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_linear_D5_0000
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:16:47.348801+00:00
-- url     : https://prove2.me/submissions/85d891e2-a298-4d13-89c7-95bdfcd38368

import Definitions.hex_49.hex_95.Def_RealPinwheel_FiveSixths_LinearTreeD5_0000
open RealPinwheel.FiveSixths
theorem solution : linearCoverCheck 216 codeFunctionD5 linearContextD5_0000 linearTreeD5_0000 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
