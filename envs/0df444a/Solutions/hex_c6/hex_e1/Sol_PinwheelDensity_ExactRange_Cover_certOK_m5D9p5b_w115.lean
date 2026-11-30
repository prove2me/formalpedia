-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w115
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:38:36.336333+00:00
-- url     : https://prove2.me/submissions/82c0aab7-5105-498a-83d6-7ac382769662

import Definitions.hex_02.hex_d1.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w115

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW115 = true := by decide +kernel
