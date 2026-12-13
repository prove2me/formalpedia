-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w44
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:33.687568+00:00
-- url     : https://prove2.me/submissions/3145d764-cc96-4ec2-9d30-d5c5256adc32

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_d4.hex_03.Def_PinwheelDensity_ExactRange_Cert_m4D8_w44
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D8W44 = true := by
  first | rfl | decide
