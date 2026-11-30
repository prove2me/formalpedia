-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w197
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:12.967099+00:00
-- url     : https://prove2.me/submissions/9ad7dd3e-1143-47d6-b3bb-74cf9cb0879f

import Definitions.hex_ad.hex_69.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w197

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W197 = true := by decide +kernel
