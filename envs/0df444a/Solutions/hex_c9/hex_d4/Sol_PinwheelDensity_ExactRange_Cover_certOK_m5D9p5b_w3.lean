-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:10:07.48681+00:00
-- url     : https://prove2.me/submissions/576b5743-c23f-43df-9407-364ce22cf161

import Definitions.hex_40.hex_b8.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w3

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW3 = true := by decide +kernel
