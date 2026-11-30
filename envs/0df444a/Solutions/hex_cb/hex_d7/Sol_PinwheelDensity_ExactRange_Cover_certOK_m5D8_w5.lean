-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:51:10.121395+00:00
-- url     : https://prove2.me/submissions/11b8b588-3e68-41ab-8314-2b6ca3d01f55

import Definitions.hex_e3.hex_1a.Def_PinwheelDensity_ExactRange_Cert_m5D8_w5

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W5 = true := by decide +kernel
