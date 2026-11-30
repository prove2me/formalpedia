-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w147
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.186043+00:00
-- url     : https://prove2.me/submissions/1ce6dfc4-453a-408a-80dc-b54c1fc22e76

import Definitions.hex_bd.hex_eb.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w147

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W147 = true := by decide +kernel
