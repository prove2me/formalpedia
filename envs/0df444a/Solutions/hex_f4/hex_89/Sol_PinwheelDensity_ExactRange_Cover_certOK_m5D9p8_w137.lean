-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w137
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:03.472951+00:00
-- url     : https://prove2.me/submissions/7653d6ed-e040-4541-bca0-aaf6572a3654

import Definitions.hex_9a.hex_59.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w137

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W137 = true := by decide +kernel
