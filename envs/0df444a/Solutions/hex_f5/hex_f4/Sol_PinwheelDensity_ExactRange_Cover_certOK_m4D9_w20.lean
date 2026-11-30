-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w20
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:45:24.468159+00:00
-- url     : https://prove2.me/submissions/7483e300-7836-4151-a312-e0a15b0b4599

import Definitions.hex_d1.hex_35.Def_PinwheelDensity_ExactRange_Cert_m4D9_w20

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W20 = true := by decide +kernel
