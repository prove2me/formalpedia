-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w96
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:26.838919+00:00
-- url     : https://prove2.me/submissions/9a0a02e0-483c-4e72-a6f9-0e9dd9c57723

import Definitions.hex_41.hex_29.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w96

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W96 = true := by decide +kernel
