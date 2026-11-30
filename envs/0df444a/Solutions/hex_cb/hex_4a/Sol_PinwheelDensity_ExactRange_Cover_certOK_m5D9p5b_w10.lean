-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:10:07.593723+00:00
-- url     : https://prove2.me/submissions/40934658-b3b6-451b-8f4d-8f5a44af561c

import Definitions.hex_2e.hex_b4.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w10

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW10 = true := by decide +kernel
