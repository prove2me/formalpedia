-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w64
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:25:48.784908+00:00
-- url     : https://prove2.me/submissions/5d147c3d-11fa-4a19-85c1-3b7f3513bb9e

import Definitions.hex_20.hex_c3.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w64

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W64 = true := by decide +kernel
