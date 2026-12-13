-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:59.917736+00:00
-- url     : https://prove2.me/submissions/a6f31465-8f9f-47e0-97e8-6ea3740412e4

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_c7.hex_97.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w8
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I6W8 = true := by
  first | rfl | decide
