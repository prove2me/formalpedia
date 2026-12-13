-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w48
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:22.074487+00:00
-- url     : https://prove2.me/submissions/8af03a76-6e9d-4192-aae2-781d0c357a5c

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_47.hex_ed.Def_PinwheelDensity_ExactRange_Cert_m4D9_w48
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D9W48 = true := by
  first | rfl | decide
