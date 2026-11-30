-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w28
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:44.816797+00:00
-- url     : https://prove2.me/submissions/640c6ee9-ef9b-4d5e-ab33-49bb73ab6cea

import Definitions.hex_b0.hex_98.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w28

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W28 = true := by decide +kernel
