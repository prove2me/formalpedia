-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w46
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:44.405525+00:00
-- url     : https://prove2.me/submissions/4f2f5a30-4812-4c1b-bb02-b1c075c834b5

import Definitions.hex_5c.hex_64.Def_PinwheelDensity_ExactRange_Cert_m4D8_w46

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W46 = true := by decide +kernel
