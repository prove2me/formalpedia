-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w39
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:19:34.590426+00:00
-- url     : https://prove2.me/submissions/9bdd50b9-6684-444b-a1df-0ead7eea3463

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_34.hex_9c.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w39
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I7W39 = true := by
  first | rfl | decide
