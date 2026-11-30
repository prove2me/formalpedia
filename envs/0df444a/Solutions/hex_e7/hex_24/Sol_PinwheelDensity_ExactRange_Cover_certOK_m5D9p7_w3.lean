-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:44.865126+00:00
-- url     : https://prove2.me/submissions/901a70f1-c2aa-47cc-b5eb-5693587aceff

import Definitions.hex_14.hex_2c.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w3

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W3 = true := by decide +kernel
