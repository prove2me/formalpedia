-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:34:54.767554+00:00
-- url     : https://prove2.me/submissions/f7f5a781-0cff-4782-b3ae-93fb7807cb19

import Definitions.hex_3e.hex_9b.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w8

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W8 = true := by decide +kernel
