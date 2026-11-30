-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5F9I1_w3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:24:01.914875+00:00
-- url     : https://prove2.me/submissions/6eb2e03f-d688-4491-ab7f-940d1d6722dc

import Definitions.hex_b8.hex_c7.Def_PinwheelDensity_ExactRange_Cert_m5F9I1_w3

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5F9I1W3 = true := by decide +kernel
