-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w79
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:21:29.161842+00:00
-- url     : https://prove2.me/submissions/058ed7f0-39e7-4166-b175-6f4b6ad1b092

import Definitions.hex_07.hex_f7.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w79

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW79 = true := by decide +kernel
