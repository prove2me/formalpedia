-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w25
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:01.583779+00:00
-- url     : https://prove2.me/submissions/98438757-6a22-4fc1-8a51-724ef63fd736

import Definitions.hex_3c.hex_eb.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w25

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W25 = true := by decide +kernel
