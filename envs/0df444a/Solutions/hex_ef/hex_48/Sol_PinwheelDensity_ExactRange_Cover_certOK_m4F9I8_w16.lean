-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w16
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:31:28.602131+00:00
-- url     : https://prove2.me/submissions/c1a9f27a-5102-4a90-915a-08a6cd3996d8

import Definitions.hex_89.hex_ca.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w16

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W16 = true := by decide +kernel
