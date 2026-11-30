-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w156
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:11:39.518133+00:00
-- url     : https://prove2.me/submissions/c2aeaaf6-14b8-4582-9ae3-6465b988caf9

import Definitions.hex_f2.hex_3b.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w156

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW156 = true := by decide +kernel
