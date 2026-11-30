-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w60
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:31:28.874417+00:00
-- url     : https://prove2.me/submissions/ae89b76b-bccb-4dc7-8044-212dfb15c46d

import Definitions.hex_c8.hex_28.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w60

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W60 = true := by decide +kernel
