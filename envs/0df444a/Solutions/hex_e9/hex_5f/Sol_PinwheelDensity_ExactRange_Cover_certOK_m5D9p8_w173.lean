-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w173
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.403387+00:00
-- url     : https://prove2.me/submissions/134d8e27-32e3-44c1-8e66-4f7f2aeb3285

import Definitions.hex_58.hex_03.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w173

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W173 = true := by decide +kernel
