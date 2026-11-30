-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:45.063601+00:00
-- url     : https://prove2.me/submissions/af6e1d5b-0bd0-45f5-a73e-e02e49773736

import Definitions.hex_17.hex_cb.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w5

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W5 = true := by decide +kernel
