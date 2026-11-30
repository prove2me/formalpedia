-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w47
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:52.174241+00:00
-- url     : https://prove2.me/submissions/bececd63-df07-485c-9df5-0aecb2726fe9

import Definitions.hex_e7.hex_a4.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w47

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W47 = true := by decide +kernel
