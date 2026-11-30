-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w123
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:19:45.723844+00:00
-- url     : https://prove2.me/submissions/61941f07-3889-49ef-a9e7-5ccc7690ebc9

import Definitions.hex_4a.hex_a3.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w123

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W123 = true := by decide +kernel
