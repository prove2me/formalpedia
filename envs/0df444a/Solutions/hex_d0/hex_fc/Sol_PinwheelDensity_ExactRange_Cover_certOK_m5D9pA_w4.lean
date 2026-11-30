-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:33:50.255791+00:00
-- url     : https://prove2.me/submissions/172c0c21-35d7-439a-a5d6-c38e71cab63e

import Definitions.hex_81.hex_4d.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w4

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW4 = true := by decide +kernel
