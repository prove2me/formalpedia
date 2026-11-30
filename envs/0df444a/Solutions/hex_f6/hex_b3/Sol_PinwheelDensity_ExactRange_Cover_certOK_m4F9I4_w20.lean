-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w20
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:05.834601+00:00
-- url     : https://prove2.me/submissions/55cbf90f-104e-495e-a7c8-d65a65dcb001

import Definitions.hex_71.hex_9b.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w20

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W20 = true := by decide +kernel
