-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:39.92248+00:00
-- url     : https://prove2.me/submissions/12ad80b1-2af1-43f9-a7d0-37b802c8671b

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_80.hex_e0.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w5
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p4W5 = true := by
  first | rfl | decide
