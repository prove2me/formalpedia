-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w198
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.496418+00:00
-- url     : https://prove2.me/submissions/9724cfd3-23fc-4fb0-be06-a113005f9df7

import Definitions.hex_11.hex_3e.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w198

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W198 = true := by decide +kernel
