-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w204
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:38.028012+00:00
-- url     : https://prove2.me/submissions/d32a678f-de28-4674-bd2a-e569525379da

import Definitions.hex_8b.hex_8e.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w204

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W204 = true := by decide +kernel
