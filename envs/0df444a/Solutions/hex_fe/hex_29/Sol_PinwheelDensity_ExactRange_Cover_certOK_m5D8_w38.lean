-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w38
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:45:07.8785+00:00
-- url     : https://prove2.me/submissions/3aecc558-2c9f-4b97-a464-0a2890838f4f

import Definitions.hex_e7.hex_03.Def_PinwheelDensity_ExactRange_Cert_m5D8_w38

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W38 = true := by decide +kernel
