-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w24
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:05.531134+00:00
-- url     : https://prove2.me/submissions/6dfd6247-f385-4965-8e96-b0cb06f5cd6c

import Definitions.hex_11.hex_ac.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w24

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W24 = true := by decide +kernel
