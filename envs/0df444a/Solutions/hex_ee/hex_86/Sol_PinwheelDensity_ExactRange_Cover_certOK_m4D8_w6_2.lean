-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:14.698929+00:00
-- url     : https://prove2.me/submissions/84ad34d5-1cac-4b83-8196-4d48533f87fe

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_f1.hex_0f.Def_PinwheelDensity_ExactRange_Cert_m4D8_w6
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D8W6 = true := by
  first | rfl | decide
