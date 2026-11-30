-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:10:08.509856+00:00
-- url     : https://prove2.me/submissions/6a7b3144-2d42-404e-80db-b9da3ca99354

import Definitions.hex_90.hex_fa.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w6

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW6 = true := by decide +kernel
