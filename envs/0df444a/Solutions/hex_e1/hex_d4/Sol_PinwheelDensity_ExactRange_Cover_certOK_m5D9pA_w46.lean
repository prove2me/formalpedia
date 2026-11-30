-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w46
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:50:49.311486+00:00
-- url     : https://prove2.me/submissions/edf2eb1f-37ff-449d-9793-afe8bfdb11f9

import Definitions.hex_35.hex_43.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w46

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW46 = true := by decide +kernel
