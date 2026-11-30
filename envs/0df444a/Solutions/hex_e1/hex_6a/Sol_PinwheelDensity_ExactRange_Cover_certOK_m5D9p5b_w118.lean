-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w118
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:29:25.345498+00:00
-- url     : https://prove2.me/submissions/52118779-677e-4a4c-99e0-d7eee247b107

import Definitions.hex_76.hex_ef.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w118

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW118 = true := by decide +kernel
