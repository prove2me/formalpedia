-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w132
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:27:02.238143+00:00
-- url     : https://prove2.me/submissions/fe34dc27-bd7e-486c-882e-4982c559dedb

import Definitions.hex_24.hex_d0.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w132

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW132 = true := by decide +kernel
