-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w82
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:24:43.778982+00:00
-- url     : https://prove2.me/submissions/c71fbd49-c9a0-46e2-9ec5-116483c9aec6

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_b9.hex_00.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w82
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p5bW82 = true := by
  first | rfl | decide
