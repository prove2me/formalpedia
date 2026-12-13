-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w86
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:15:41.574763+00:00
-- url     : https://prove2.me/submissions/98baa393-92fd-42f4-963a-b40ba2528d55

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_ae.hex_38.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w86
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p4W86 = true := by
  first | rfl | decide
