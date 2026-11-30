-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w103
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:37:35.410759+00:00
-- url     : https://prove2.me/submissions/7f49e54b-afa3-4a33-a9f2-3518d2567c01

import Definitions.hex_73.hex_f4.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w103

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW103 = true := by decide +kernel
