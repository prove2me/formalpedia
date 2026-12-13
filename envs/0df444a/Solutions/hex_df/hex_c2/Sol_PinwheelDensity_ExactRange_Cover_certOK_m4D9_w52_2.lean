-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w52
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:22.547768+00:00
-- url     : https://prove2.me/submissions/563e710f-2526-483e-b283-58d6309b30a9

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_33.hex_85.Def_PinwheelDensity_ExactRange_Cert_m4D9_w52
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D9W52 = true := by
  first | rfl | decide
