-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w18
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:27:02.38571+00:00
-- url     : https://prove2.me/submissions/4dfd67f6-44b7-4a3e-bf67-7f1b09839187

import Definitions.hex_59.hex_cc.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w18

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW18 = true := by decide +kernel
