-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w39
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:35:58.687754+00:00
-- url     : https://prove2.me/submissions/a7f1307c-406c-4f7d-8d47-53029a8afae3

import Definitions.hex_d9.hex_c7.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w39

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W39 = true := by decide +kernel
