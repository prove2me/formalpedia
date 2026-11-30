-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w52
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:15.635757+00:00
-- url     : https://prove2.me/submissions/6a0aa3f6-9b57-4644-bf8c-8cbf0c9006b0

import Definitions.hex_90.hex_f5.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w52

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W52 = true := by decide +kernel
