-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w34
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:31:28.69713+00:00
-- url     : https://prove2.me/submissions/1a94e80c-ba82-4a9b-bda9-60f67b9b8566

import Definitions.hex_6a.hex_c7.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w34

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W34 = true := by decide +kernel
