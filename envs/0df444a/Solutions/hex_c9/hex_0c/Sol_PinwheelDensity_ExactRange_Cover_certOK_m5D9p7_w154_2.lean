-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w154
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:22:12.848906+00:00
-- url     : https://prove2.me/submissions/9b6ea0a1-fdf2-4168-8746-b3e62e2d00b3

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_0f.hex_50.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w154
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p7W154 = true := by
  first | rfl | decide
