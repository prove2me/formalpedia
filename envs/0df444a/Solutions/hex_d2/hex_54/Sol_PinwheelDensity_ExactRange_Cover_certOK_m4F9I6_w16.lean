-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w16
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:19.413065+00:00
-- url     : https://prove2.me/submissions/6c189d7c-b411-41f9-bb30-cbccbcdedf20

import Definitions.hex_68.hex_56.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w16

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W16 = true := by decide +kernel
