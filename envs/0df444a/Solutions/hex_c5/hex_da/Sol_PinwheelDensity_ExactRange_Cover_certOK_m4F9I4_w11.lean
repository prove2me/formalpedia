-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:05.286525+00:00
-- url     : https://prove2.me/submissions/5c77a89a-b3f9-4126-be81-ffd6c0af07f8

import Definitions.hex_c6.hex_f6.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w11

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W11 = true := by decide +kernel
