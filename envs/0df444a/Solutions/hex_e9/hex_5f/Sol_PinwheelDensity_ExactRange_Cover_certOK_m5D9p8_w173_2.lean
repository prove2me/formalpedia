-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w173
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:22:16.112011+00:00
-- url     : https://prove2.me/submissions/f86a15c8-c75d-4569-a6fe-35fb59e32c82

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_58.hex_03.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w173
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W173 = true := by
  first | rfl | decide
