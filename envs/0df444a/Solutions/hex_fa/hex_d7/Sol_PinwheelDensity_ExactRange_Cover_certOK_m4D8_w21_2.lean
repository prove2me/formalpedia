-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w21
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:35.329074+00:00
-- url     : https://prove2.me/submissions/c0e1fcfb-a973-470f-85fd-d3a3ed2259a8

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_4b.hex_b7.Def_PinwheelDensity_ExactRange_Cert_m4D8_w21
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D8W21 = true := by
  first | rfl | decide
