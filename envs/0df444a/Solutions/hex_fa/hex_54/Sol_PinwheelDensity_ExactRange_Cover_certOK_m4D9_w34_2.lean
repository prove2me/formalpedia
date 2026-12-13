-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w34
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:23.679922+00:00
-- url     : https://prove2.me/submissions/a6da1953-b23b-487d-acf9-da1f963e4591

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_f1.hex_f0.Def_PinwheelDensity_ExactRange_Cert_m4D9_w34
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D9W34 = true := by
  first | rfl | decide
