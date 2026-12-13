-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w30
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:31.953172+00:00
-- url     : https://prove2.me/submissions/77c9052b-12f2-4f71-9da4-470887712e01

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_53.hex_45.Def_PinwheelDensity_ExactRange_Cert_m4D8_w30
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D8W30 = true := by
  first | rfl | decide
