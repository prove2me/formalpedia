-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I2_w10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:02:05.029463+00:00
-- url     : https://prove2.me/submissions/dbd56d16-6e03-4ef9-98dc-eddaff0d0c30

import Definitions.hex_d3.hex_08.Def_PinwheelDensity_ExactRange_Cert_m4F9I2_w10

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I2W10 = true := by decide +kernel
