-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w141
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:10.987529+00:00
-- url     : https://prove2.me/submissions/ee8ff47b-f74d-46b6-8a98-4de98ce0db7a

import Definitions.hex_09.hex_b4.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w141

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W141 = true := by decide +kernel
