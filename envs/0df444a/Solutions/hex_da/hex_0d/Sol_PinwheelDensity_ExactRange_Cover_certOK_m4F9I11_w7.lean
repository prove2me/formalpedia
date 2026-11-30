-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I11_w7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:22.817378+00:00
-- url     : https://prove2.me/submissions/66684ae2-a172-461e-8468-6e6c8abcc2ae

import Definitions.hex_5b.hex_03.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w7

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I11W7 = true := by decide +kernel
