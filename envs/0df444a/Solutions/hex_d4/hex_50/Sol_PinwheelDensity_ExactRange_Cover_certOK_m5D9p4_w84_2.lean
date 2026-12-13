-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w84
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:15:41.834032+00:00
-- url     : https://prove2.me/submissions/0d99dab3-641d-44ab-b125-baa9590e5ff6

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_2f.hex_94.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w84
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p4W84 = true := by
  first | rfl | decide
