-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w10
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:32.069571+00:00
-- url     : https://prove2.me/submissions/f9cb9243-8e4a-4a3c-bdb0-d7b972a56d3c

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_51.hex_f9.Def_PinwheelDensity_ExactRange_Cert_m4D8_w10
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D8W10 = true := by
  first | rfl | decide
