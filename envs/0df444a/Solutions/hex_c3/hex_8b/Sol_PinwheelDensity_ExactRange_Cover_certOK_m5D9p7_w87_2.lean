-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w87
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:03.140886+00:00
-- url     : https://prove2.me/submissions/42a8f468-38f9-4e41-8abb-6cc1a1f13ae1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_4d.hex_91.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w87
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p7W87 = true := by
  first | rfl | decide
