-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w152
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:28:37.9171+00:00
-- url     : https://prove2.me/submissions/8d3cd81b-ccac-4501-8dea-d1b2c90e0efa

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_ef.hex_43.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w152
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p5bW152 = true := by
  first | rfl | decide
