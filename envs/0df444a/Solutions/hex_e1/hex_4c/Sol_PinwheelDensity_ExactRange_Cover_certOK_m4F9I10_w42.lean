-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w42
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:42:44.953529+00:00
-- url     : https://prove2.me/submissions/6c4b4f07-cd1d-40e4-aa9e-4a13d3049dce

import Definitions.hex_64.hex_f1.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w42

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W42 = true := by decide +kernel
