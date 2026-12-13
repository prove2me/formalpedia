-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w13
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:32.147109+00:00
-- url     : https://prove2.me/submissions/cf055e95-71fe-4b09-b3c7-8647a8fee5d4

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_8e.hex_d8.Def_PinwheelDensity_ExactRange_Cert_m4D8_w13
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D8W13 = true := by
  first | rfl | decide
