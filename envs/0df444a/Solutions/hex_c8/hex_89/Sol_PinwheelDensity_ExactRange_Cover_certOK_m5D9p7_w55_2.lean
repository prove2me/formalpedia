-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w55
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:01.664844+00:00
-- url     : https://prove2.me/submissions/efe61e2f-8e81-4040-924e-1875a8b3b882

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_3b.hex_49.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w55
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p7W55 = true := by
  first | rfl | decide
