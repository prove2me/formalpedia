-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w90
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:41.303472+00:00
-- url     : https://prove2.me/submissions/49df85f5-fe5e-4c4f-b3d0-00c20f43a097

import Definitions.hex_7f.hex_9e.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w90

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W90 = true := by decide +kernel
