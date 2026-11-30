-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w42
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:10:08.914346+00:00
-- url     : https://prove2.me/submissions/8d51c155-8cc7-4bac-92de-3b6b3a603183

import Definitions.hex_0e.hex_19.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w42

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW42 = true := by decide +kernel
