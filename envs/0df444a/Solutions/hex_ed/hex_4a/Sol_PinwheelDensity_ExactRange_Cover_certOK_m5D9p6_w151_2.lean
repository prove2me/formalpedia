-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w151
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:24:41.857791+00:00
-- url     : https://prove2.me/submissions/3a12e9ef-70b0-4b40-a107-c2b37ce8f72d

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_8e.hex_03.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w151
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p6W151 = true := by
  first | rfl | decide
