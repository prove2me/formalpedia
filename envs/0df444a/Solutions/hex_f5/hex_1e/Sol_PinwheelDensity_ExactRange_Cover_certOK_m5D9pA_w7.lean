-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:33:37.5382+00:00
-- url     : https://prove2.me/submissions/c013cd5e-ec95-4d88-b633-21d64a8c6674

import Definitions.hex_3c.hex_fb.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w7

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW7 = true := by decide +kernel
