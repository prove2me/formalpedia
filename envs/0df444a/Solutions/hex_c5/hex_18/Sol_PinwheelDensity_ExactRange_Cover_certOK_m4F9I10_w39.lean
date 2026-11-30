-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w39
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:43:11.789288+00:00
-- url     : https://prove2.me/submissions/6572a0f7-8ee6-4879-bb03-61680de92040

import Definitions.hex_5d.hex_42.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w39

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W39 = true := by decide +kernel
