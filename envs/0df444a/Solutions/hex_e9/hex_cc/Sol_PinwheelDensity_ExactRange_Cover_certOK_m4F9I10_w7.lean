-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:42:54.546267+00:00
-- url     : https://prove2.me/submissions/947a5cf9-f218-4b34-a1c0-c62456bca06a

import Definitions.hex_cc.hex_c6.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w7

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W7 = true := by decide +kernel
