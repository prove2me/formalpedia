-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w195
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:12.5939+00:00
-- url     : https://prove2.me/submissions/983e3d79-b3fb-41a9-b6d9-929d77acf2ac

import Definitions.hex_ce.hex_47.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w195

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W195 = true := by decide +kernel
