-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w19
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:34.141075+00:00
-- url     : https://prove2.me/submissions/a0f1243f-e56a-4e5c-87ac-858c6d76a22a

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_23.hex_55.Def_PinwheelDensity_ExactRange_Cert_m4D8_w19
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D8W19 = true := by
  first | rfl | decide
