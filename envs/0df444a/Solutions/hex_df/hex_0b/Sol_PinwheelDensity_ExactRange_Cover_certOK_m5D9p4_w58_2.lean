-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w58
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:14:54.356728+00:00
-- url     : https://prove2.me/submissions/ba99a789-bcc8-40e6-a0f7-c0e0b8cd7175

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_8f.hex_14.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w58
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p4W58 = true := by
  first | rfl | decide
