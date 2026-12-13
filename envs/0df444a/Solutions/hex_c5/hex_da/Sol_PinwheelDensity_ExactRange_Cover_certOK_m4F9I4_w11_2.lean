-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w11
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:28.070491+00:00
-- url     : https://prove2.me/submissions/6f29646e-861f-4e6d-8711-2f908b71d13d

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_c6.hex_f6.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w11
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I4W11 = true := by
  first | rfl | decide
