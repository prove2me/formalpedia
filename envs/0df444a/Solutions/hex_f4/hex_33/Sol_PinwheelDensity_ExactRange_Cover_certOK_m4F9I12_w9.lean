-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I12_w9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:02:10.340275+00:00
-- url     : https://prove2.me/submissions/ac9b28b0-ed7d-4bc9-ad18-6c903f1a705f

import Definitions.hex_23.hex_6d.Def_PinwheelDensity_ExactRange_Cert_m4F9I12_w9

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I12W9 = true := by decide +kernel
