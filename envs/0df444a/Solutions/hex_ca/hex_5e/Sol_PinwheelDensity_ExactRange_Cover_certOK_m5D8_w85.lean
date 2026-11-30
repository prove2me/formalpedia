-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w85
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:42:07.433715+00:00
-- url     : https://prove2.me/submissions/4668e1af-8fcd-4885-b49a-a9d62332fa86

import Definitions.hex_93.hex_1c.Def_PinwheelDensity_ExactRange_Cert_m5D8_w85

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W85 = true := by decide +kernel
