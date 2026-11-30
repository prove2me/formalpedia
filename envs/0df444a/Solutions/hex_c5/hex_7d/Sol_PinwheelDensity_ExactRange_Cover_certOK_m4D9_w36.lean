-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w36
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:03:11.025875+00:00
-- url     : https://prove2.me/submissions/47839d92-432e-41ca-947b-8d21f611a880

import Definitions.hex_c1.hex_71.Def_PinwheelDensity_ExactRange_Cert_m4D9_w36

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W36 = true := by decide +kernel
