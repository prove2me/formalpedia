-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w83
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:21.455081+00:00
-- url     : https://prove2.me/submissions/931d437f-9a5f-4a9c-94f9-6811b71e5695

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_2e.hex_d1.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w83
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W83 = true := by
  first | rfl | decide
