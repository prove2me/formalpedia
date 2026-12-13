-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:35.760565+00:00
-- url     : https://prove2.me/submissions/b71fe239-6455-4445-8c9a-5d3d555212ef

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_17.hex_cb.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w5
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p7W5 = true := by
  first | rfl | decide
