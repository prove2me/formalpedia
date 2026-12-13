-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w55
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:14:06.361131+00:00
-- url     : https://prove2.me/submissions/290b9706-dd29-4689-ace0-661cd99436c5

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_03.hex_c7.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w55
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p6W55 = true := by
  first | rfl | decide
