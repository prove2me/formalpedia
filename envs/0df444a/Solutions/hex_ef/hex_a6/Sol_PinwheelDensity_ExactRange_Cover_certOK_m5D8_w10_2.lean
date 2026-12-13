-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w10
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:21.359046+00:00
-- url     : https://prove2.me/submissions/baa62994-cbce-49a1-8f62-716aaff459d1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_d0.hex_e8.Def_PinwheelDensity_ExactRange_Cert_m5D8_w10
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W10 = true := by
  first | rfl | decide
