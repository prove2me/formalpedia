-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w152
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.374163+00:00
-- url     : https://prove2.me/submissions/3b69d004-5f00-42fa-a3cc-be56a4f94ca8

import Definitions.hex_ef.hex_43.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w152

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW152 = true := by decide +kernel
