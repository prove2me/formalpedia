-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:15.552876+00:00
-- url     : https://prove2.me/submissions/0741ff95-0259-49be-b6db-28d141268a08

import Definitions.hex_11.hex_d3.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w4

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW4 = true := by decide +kernel
