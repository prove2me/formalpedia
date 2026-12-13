-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w106
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:22:14.5909+00:00
-- url     : https://prove2.me/submissions/d3532772-a2be-4155-aec6-b0113853c471

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_a0.hex_88.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w106
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p7W106 = true := by
  first | rfl | decide
