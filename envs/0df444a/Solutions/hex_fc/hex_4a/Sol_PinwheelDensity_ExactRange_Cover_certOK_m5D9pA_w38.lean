-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w38
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:28:17.54176+00:00
-- url     : https://prove2.me/submissions/07dc8c21-b90c-481d-adc6-49eb1fd5ddae

import Definitions.hex_1a.hex_76.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w38

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW38 = true := by decide +kernel
