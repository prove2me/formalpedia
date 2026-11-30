-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w70
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:44:28.756642+00:00
-- url     : https://prove2.me/submissions/d8da194f-813d-48dd-9819-d4d0d97d379b

import Definitions.hex_a9.hex_c5.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w70

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W70 = true := by decide +kernel
