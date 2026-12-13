-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w52
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:27.795708+00:00
-- url     : https://prove2.me/submissions/5221fa6f-36ac-4165-a292-a8d921c0acbd

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_90.hex_f5.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w52
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I4W52 = true := by
  first | rfl | decide
