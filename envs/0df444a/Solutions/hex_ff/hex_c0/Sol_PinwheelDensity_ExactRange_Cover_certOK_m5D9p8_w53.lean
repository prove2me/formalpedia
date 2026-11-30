-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w53
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:25:48.261003+00:00
-- url     : https://prove2.me/submissions/9a58def0-b082-44fc-b214-8fd657ed5f23

import Definitions.hex_31.hex_b6.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w53

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W53 = true := by decide +kernel
