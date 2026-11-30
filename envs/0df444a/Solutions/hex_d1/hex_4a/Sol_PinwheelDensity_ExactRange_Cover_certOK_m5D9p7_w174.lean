-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w174
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:55.810489+00:00
-- url     : https://prove2.me/submissions/679dd34c-0dba-4367-bb56-f9f1b1f8ef87

import Definitions.hex_7e.hex_b5.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w174

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W174 = true := by decide +kernel
