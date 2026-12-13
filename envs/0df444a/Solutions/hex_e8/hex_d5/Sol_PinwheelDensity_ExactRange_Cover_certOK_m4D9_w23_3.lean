-- Prove2me | solution 3 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w23
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:31.866582+00:00
-- url     : https://prove2.me/submissions/370fe2e8-a2c6-4679-a8b6-e85e788411d6

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_08.hex_09.Def_PinwheelDensity_ExactRange_Cert_m4D9_w23
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D9W23 = true := by
  first | rfl | decide
