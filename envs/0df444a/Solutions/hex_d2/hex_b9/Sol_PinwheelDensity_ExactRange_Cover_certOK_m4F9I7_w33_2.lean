-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w33
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:19:34.978637+00:00
-- url     : https://prove2.me/submissions/1023a3a9-1b48-4be9-87f4-590359b2405a

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_af.hex_34.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w33
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I7W33 = true := by
  first | rfl | decide
