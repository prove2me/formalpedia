-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w24
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:02.920905+00:00
-- url     : https://prove2.me/submissions/e1badf8a-9efc-4974-8f7a-f506eded0ffb

import Definitions.hex_16.hex_74.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w24

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W24 = true := by decide +kernel
