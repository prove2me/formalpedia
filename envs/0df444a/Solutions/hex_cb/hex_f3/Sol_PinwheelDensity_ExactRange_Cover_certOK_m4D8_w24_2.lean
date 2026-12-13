-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w24
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:33.763829+00:00
-- url     : https://prove2.me/submissions/eaee4c92-cc91-416f-8978-d4a67630b7c4

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_33.hex_8a.Def_PinwheelDensity_ExactRange_Cert_m4D8_w24
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D8W24 = true := by
  first | rfl | decide
