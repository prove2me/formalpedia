-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w45
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:42:53.762338+00:00
-- url     : https://prove2.me/submissions/96df6a5b-7bf7-4dae-adeb-4cb2c3232dbd

import Definitions.hex_26.hex_53.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w45

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W45 = true := by decide +kernel
