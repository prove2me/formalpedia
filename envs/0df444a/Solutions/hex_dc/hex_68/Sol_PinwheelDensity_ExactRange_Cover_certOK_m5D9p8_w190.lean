-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w190
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.934043+00:00
-- url     : https://prove2.me/submissions/9d2b20f7-7c71-4afc-9a2a-142eccf044b0

import Definitions.hex_5c.hex_a9.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w190

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W190 = true := by decide +kernel
