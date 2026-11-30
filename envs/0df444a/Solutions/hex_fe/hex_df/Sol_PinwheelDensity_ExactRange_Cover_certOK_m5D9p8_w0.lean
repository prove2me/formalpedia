-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:25:48.107302+00:00
-- url     : https://prove2.me/submissions/f44912a0-123a-4532-9b0e-dabf110e7936

import Definitions.hex_27.hex_a0.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w0

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W0 = true := by decide +kernel
