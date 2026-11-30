-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w141
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:27:02.347354+00:00
-- url     : https://prove2.me/submissions/d5be95d0-7f1d-4143-922a-529a35a5d4cb

import Definitions.hex_ed.hex_54.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w141

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW141 = true := by decide +kernel
