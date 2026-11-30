-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w43
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.359546+00:00
-- url     : https://prove2.me/submissions/fb7e9c5e-ce33-43f4-bf03-0d5f3b4c9361

import Definitions.hex_6c.hex_1c.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w43

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW43 = true := by decide +kernel
