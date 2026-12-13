-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w34
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:52.208999+00:00
-- url     : https://prove2.me/submissions/9d41747f-edfc-4c60-a2eb-d8371ac111aa

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_88.hex_3c.Def_PinwheelDensity_ExactRange_Cert_m4D8_w34
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D8W34 = true := by
  first | rfl | decide
