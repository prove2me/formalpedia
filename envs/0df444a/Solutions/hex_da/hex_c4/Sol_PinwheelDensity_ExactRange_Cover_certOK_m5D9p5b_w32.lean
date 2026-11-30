-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w32
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:10:08.777138+00:00
-- url     : https://prove2.me/submissions/f2bc878d-daa0-4b13-9095-d51e9eff8355

import Definitions.hex_a6.hex_5d.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w32

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW32 = true := by decide +kernel
