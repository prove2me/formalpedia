-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:40.909613+00:00
-- url     : https://prove2.me/submissions/f158e0c6-bf31-4c2a-b303-fc94eb452988

import Definitions.hex_f7.hex_44.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w12

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W12 = true := by decide +kernel
