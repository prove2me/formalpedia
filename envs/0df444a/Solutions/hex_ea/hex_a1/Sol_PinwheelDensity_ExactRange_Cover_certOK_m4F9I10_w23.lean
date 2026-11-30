-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w23
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:43:15.490237+00:00
-- url     : https://prove2.me/submissions/53988edb-fce9-412d-ab26-545a6fb5acaf

import Definitions.hex_69.hex_d5.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w23

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W23 = true := by decide +kernel
