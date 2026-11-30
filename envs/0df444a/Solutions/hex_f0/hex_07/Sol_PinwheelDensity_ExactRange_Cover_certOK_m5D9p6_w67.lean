-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w67
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:51.174997+00:00
-- url     : https://prove2.me/submissions/b9202e7e-d6c4-4f5a-9925-15288cf4c2d9

import Definitions.hex_33.hex_44.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w67

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W67 = true := by decide +kernel
