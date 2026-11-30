-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:22:48.437972+00:00
-- url     : https://prove2.me/submissions/9a2dc81b-22f1-4973-a90f-4e19df6ef9dd

import Definitions.hex_f4.hex_b5.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w6

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W6 = true := by decide +kernel
