-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:28.736714+00:00
-- url     : https://prove2.me/submissions/2f195b14-5e06-4d30-a19a-4f49d1232ea5

import Definitions.hex_20.hex_f9.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w10

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W10 = true := by decide +kernel
