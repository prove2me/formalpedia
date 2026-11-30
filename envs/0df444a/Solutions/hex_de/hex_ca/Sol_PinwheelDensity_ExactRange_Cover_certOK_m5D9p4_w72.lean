-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w72
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:21:59.306451+00:00
-- url     : https://prove2.me/submissions/33265999-d3af-4174-9e5a-74fd72df9ce9

import Definitions.hex_6d.hex_22.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w72

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W72 = true := by decide +kernel
