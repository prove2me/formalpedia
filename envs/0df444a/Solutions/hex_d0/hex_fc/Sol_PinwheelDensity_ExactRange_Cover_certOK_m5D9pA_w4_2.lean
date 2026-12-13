-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:41.326808+00:00
-- url     : https://prove2.me/submissions/84fa3a64-d8e0-49df-be34-b22a0cf88fab

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_81.hex_4d.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w4
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9pAW4 = true := by
  first | rfl | decide
