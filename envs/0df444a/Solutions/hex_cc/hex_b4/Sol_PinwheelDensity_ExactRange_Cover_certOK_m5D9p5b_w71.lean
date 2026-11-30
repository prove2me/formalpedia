-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w71
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:29:25.489683+00:00
-- url     : https://prove2.me/submissions/6e2163f9-3c58-48c3-a3e6-3e8af98384ec

import Definitions.hex_58.hex_4d.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w71

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW71 = true := by decide +kernel
