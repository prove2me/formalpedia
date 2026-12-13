-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w18
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:24.074377+00:00
-- url     : https://prove2.me/submissions/e6db4a78-b3e6-4c87-b144-72a0b8db9474

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_ff.hex_eb.Def_PinwheelDensity_ExactRange_Cert_m4D9_w18
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D9W18 = true := by
  first | rfl | decide
