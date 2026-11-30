-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w35
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:03.278661+00:00
-- url     : https://prove2.me/submissions/4c5728a5-2410-41ec-b819-202f3d8165c7

import Definitions.hex_e2.hex_14.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w35

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W35 = true := by decide +kernel
