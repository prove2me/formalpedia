-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w24
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:51:10.127202+00:00
-- url     : https://prove2.me/submissions/e6091c3c-8997-4093-92c6-27bf2466f130

import Definitions.hex_ee.hex_98.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w24

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W24 = true := by decide +kernel
