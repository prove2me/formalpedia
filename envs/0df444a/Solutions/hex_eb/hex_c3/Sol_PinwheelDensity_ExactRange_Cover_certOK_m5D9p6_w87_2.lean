-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w87
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:14:06.49974+00:00
-- url     : https://prove2.me/submissions/217a704a-5a81-4516-ac45-bc0a47c14fd8

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_bd.hex_0e.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w87
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p6W87 = true := by
  first | rfl | decide
