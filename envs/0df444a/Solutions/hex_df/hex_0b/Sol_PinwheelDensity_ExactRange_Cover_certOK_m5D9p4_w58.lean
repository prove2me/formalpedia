-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w58
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:13:17.903381+00:00
-- url     : https://prove2.me/submissions/9d1b8a21-848e-48e5-aaa1-86477bba328e

import Definitions.hex_8f.hex_14.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w58

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W58 = true := by decide +kernel
