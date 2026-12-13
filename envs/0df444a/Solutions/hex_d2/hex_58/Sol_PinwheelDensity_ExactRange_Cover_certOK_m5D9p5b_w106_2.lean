-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w106
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:28:38.273859+00:00
-- url     : https://prove2.me/submissions/87be09be-3fcf-44f5-89bc-ca53a6d2ca5f

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_d3.hex_b6.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w106
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p5bW106 = true := by
  first | rfl | decide
