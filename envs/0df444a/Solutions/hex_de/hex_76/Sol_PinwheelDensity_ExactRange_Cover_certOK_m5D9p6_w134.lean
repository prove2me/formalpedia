-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w134
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:36:18.732176+00:00
-- url     : https://prove2.me/submissions/3de7e222-057e-4069-bafe-986afb9f32c2

import Definitions.hex_38.hex_ff.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w134

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W134 = true := by decide +kernel
