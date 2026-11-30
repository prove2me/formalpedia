-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w74
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:13:46.906778+00:00
-- url     : https://prove2.me/submissions/3d6f4ec5-efa8-4d7e-aa80-2d72f315fe3c

import Definitions.hex_ae.hex_04.Def_PinwheelDensity_ExactRange_Cert_m5D8_w74

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W74 = true := by decide +kernel
