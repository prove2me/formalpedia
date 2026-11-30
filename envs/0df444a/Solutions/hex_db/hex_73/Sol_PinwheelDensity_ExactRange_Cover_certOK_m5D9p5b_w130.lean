-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w130
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.384546+00:00
-- url     : https://prove2.me/submissions/56ff70bb-fb0c-435b-8be0-073252b80e20

import Definitions.hex_d1.hex_18.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w130

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW130 = true := by decide +kernel
