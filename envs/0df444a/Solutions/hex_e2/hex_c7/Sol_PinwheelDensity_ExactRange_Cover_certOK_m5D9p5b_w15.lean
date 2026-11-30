-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:21:54.195173+00:00
-- url     : https://prove2.me/submissions/e6ae6f02-efb0-49e8-9517-441dcf04db7b

import Definitions.hex_e9.hex_a8.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w15

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW15 = true := by decide +kernel
