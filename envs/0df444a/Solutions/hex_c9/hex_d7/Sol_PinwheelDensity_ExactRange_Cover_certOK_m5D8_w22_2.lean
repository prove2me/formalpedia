-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w22
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:21.144898+00:00
-- url     : https://prove2.me/submissions/4b7ed670-5ace-4cd7-abdd-a768955dc8f9

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_5a.hex_b0.Def_PinwheelDensity_ExactRange_Cert_m5D8_w22
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W22 = true := by
  first | rfl | decide
