-- Prove2me | solution 3 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w134
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:23:25.350876+00:00
-- url     : https://prove2.me/submissions/22f83ff2-f363-4f12-bcff-0f8f8ebb678e

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_38.hex_ff.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w134
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p6W134 = true := by
  first | rfl | decide
