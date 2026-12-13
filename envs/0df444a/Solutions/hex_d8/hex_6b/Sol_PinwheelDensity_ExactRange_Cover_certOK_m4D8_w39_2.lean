-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w39
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:33.126355+00:00
-- url     : https://prove2.me/submissions/2e8e2673-c681-4d4d-9928-54a996d910fe

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_94.hex_f4.Def_PinwheelDensity_ExactRange_Cert_m4D8_w39
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D8W39 = true := by
  first | rfl | decide
