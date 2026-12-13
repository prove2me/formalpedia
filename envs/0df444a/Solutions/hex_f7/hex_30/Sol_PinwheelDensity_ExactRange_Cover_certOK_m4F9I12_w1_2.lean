-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I12_w1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:19:36.954532+00:00
-- url     : https://prove2.me/submissions/9e3c5898-cec2-4071-a106-8230b5491dee

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_bc.hex_8e.Def_PinwheelDensity_ExactRange_Cert_m4F9I12_w1
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I12W1 = true := by
  first | rfl | decide
