-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w85
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:15:41.812072+00:00
-- url     : https://prove2.me/submissions/910dc1eb-b3a8-4db4-9e56-aa22d73d77e2

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_6a.hex_86.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w85
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p4W85 = true := by
  first | rfl | decide
