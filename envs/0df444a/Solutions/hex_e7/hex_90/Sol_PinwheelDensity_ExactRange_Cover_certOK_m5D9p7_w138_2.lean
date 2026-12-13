-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w138
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:22:14.415399+00:00
-- url     : https://prove2.me/submissions/4887bec5-3c5b-41b3-b3a8-83ea8fb0e813

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_1c.hex_3a.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w138
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p7W138 = true := by
  first | rfl | decide
