-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:51:26.539697+00:00
-- url     : https://prove2.me/submissions/0fea9c9d-d5a1-42cc-9e1c-8da454dc6b71

import Definitions.hex_f0.hex_cd.Def_PinwheelDensity_ExactRange_Cert_m5D8_w3

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W3 = true := by decide +kernel
