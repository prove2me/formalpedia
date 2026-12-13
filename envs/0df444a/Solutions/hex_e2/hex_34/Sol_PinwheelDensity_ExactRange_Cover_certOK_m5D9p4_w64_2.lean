-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w64
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:14:53.986633+00:00
-- url     : https://prove2.me/submissions/a2092b45-97da-4b5d-b46b-f67f6d1cf70b

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_1f.hex_29.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w64
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p4W64 = true := by
  first | rfl | decide
