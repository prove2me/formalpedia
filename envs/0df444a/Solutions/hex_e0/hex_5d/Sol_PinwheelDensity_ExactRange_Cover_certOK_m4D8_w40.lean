-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w40
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:04.646638+00:00
-- url     : https://prove2.me/submissions/eb73d39d-32bf-4083-9893-9e4cca3c116a

import Definitions.hex_77.hex_5d.Def_PinwheelDensity_ExactRange_Cert_m4D8_w40

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W40 = true := by decide +kernel
