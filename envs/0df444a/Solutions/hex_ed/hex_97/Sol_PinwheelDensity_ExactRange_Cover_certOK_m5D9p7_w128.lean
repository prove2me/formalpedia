-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w128
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:44:34.121033+00:00
-- url     : https://prove2.me/submissions/8a33be78-c578-4aee-b2f9-54185527bc6d

import Definitions.hex_c7.hex_89.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w128

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W128 = true := by decide +kernel
