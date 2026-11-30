-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w84
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:01:17.020288+00:00
-- url     : https://prove2.me/submissions/cabcbe82-56bf-4412-9791-26b9e35a4593

import Definitions.hex_4b.hex_18.Def_PinwheelDensity_ExactRange_Cert_m5D8_w84

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W84 = true := by decide +kernel
