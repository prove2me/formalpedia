-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:02:32.135152+00:00
-- url     : https://prove2.me/submissions/7d242524-d72e-41c3-b1ca-330277eec241

import Definitions.hex_c1.hex_68.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w13

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W13 = true := by decide +kernel
