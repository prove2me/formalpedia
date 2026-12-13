-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w31
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:19:35.403753+00:00
-- url     : https://prove2.me/submissions/4c1aab8c-208e-4a9a-8ea2-8ab2ddc56a67

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_7f.hex_28.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w31
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I6W31 = true := by
  first | rfl | decide
