-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w45
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:49:59.247138+00:00
-- url     : https://prove2.me/submissions/436f11ca-df06-418e-81cf-e66752c8deab

import Definitions.hex_12.hex_d1.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w45

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW45 = true := by decide +kernel
