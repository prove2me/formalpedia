-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w54
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:04:48.995135+00:00
-- url     : https://prove2.me/submissions/4ae622e3-e107-44de-a4fa-570f25017ab0

import Definitions.hex_20.hex_3c.Def_PinwheelDensity_ExactRange_Cert_m5D8_w54

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W54 = true := by decide +kernel
