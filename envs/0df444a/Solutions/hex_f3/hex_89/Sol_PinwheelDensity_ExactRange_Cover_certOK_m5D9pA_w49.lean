-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w49
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:31:00.95174+00:00
-- url     : https://prove2.me/submissions/c40ef2cb-6b3f-4510-a459-22640783c8d1

import Definitions.hex_a6.hex_0a.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w49

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW49 = true := by decide +kernel
