-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w123
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:24:41.975394+00:00
-- url     : https://prove2.me/submissions/01eaf8e8-7f62-4214-a0f2-49f157e149f1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_4a.hex_a3.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w123
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p6W123 = true := by
  first | rfl | decide
