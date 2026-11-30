-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w128
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:33:48.299136+00:00
-- url     : https://prove2.me/submissions/b34c3594-b1ef-445d-aeb6-2561b844fbab

import Definitions.hex_9e.hex_e6.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w128

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W128 = true := by decide +kernel
