-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w24
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:04.924221+00:00
-- url     : https://prove2.me/submissions/1546910d-8e19-47b3-93f9-01b9afddbf93

import Definitions.hex_03.hex_39.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w24

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I5W24 = true := by decide +kernel
