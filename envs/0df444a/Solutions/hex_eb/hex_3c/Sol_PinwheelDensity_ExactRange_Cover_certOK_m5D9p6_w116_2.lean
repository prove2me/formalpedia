-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w116
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:24:42.394407+00:00
-- url     : https://prove2.me/submissions/2b993904-dffb-4467-a720-a85ab3df6c7d

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_5f.hex_14.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w116
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p6W116 = true := by
  first | rfl | decide
