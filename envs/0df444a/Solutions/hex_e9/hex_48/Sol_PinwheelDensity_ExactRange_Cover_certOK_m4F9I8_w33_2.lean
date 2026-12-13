-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w33
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:16:52.008152+00:00
-- url     : https://prove2.me/submissions/33f946b1-8340-4fc3-9f09-8944687c6b75

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_1d.hex_4d.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w33
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I8W33 = true := by
  first | rfl | decide
