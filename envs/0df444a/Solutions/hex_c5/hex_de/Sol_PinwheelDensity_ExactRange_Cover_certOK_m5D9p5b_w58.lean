-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w58
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:43:11.138793+00:00
-- url     : https://prove2.me/submissions/c3653047-3938-4657-b83c-53151a3ed47c

import Definitions.hex_e1.hex_2d.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w58

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW58 = true := by decide +kernel
