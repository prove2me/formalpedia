-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w26
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:29:25.522655+00:00
-- url     : https://prove2.me/submissions/ac13e893-09a7-4e0e-9f42-08fa91a072b9

import Definitions.hex_16.hex_75.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w26

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW26 = true := by decide +kernel
