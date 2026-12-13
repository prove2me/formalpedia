-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w81
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:24:43.686558+00:00
-- url     : https://prove2.me/submissions/89ec76c6-7eac-4707-b496-c3bf402df4a6

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_e3.hex_98.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w81
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p5bW81 = true := by
  first | rfl | decide
