-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w72
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:10:08.90514+00:00
-- url     : https://prove2.me/submissions/ff9a0800-af46-428b-8923-1f9d1d2e8ec7

import Definitions.hex_13.hex_f2.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w72

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW72 = true := by decide +kernel
