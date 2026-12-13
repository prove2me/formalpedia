-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w43
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:34.136975+00:00
-- url     : https://prove2.me/submissions/ab7be4d0-7e1e-4277-aeee-4d3c59104500

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_29.hex_bd.Def_PinwheelDensity_ExactRange_Cert_m4D8_w43
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D8W43 = true := by
  first | rfl | decide
