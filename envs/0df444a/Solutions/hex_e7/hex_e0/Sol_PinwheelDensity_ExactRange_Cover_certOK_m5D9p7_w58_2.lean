-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w58
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:02.040713+00:00
-- url     : https://prove2.me/submissions/bebb7705-0ba6-4996-b4f2-72d43c391de4

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_62.hex_8a.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w58
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p7W58 = true := by
  first | rfl | decide
