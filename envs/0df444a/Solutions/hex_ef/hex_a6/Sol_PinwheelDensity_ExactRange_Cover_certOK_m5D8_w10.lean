-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:04:45.948851+00:00
-- url     : https://prove2.me/submissions/5a8ce577-b24b-4857-b5c8-7cf6b6c9418e

import Definitions.hex_d0.hex_e8.Def_PinwheelDensity_ExactRange_Cert_m5D8_w10

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W10 = true := by decide +kernel
