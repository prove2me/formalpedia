-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w147
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.474134+00:00
-- url     : https://prove2.me/submissions/b4d560fe-16c3-4f81-b8ab-8f9e66a7518f

import Definitions.hex_01.hex_54.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w147

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW147 = true := by decide +kernel
