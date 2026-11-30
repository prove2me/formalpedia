-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:56:55.482213+00:00
-- url     : https://prove2.me/submissions/f1f354d6-78ce-4af7-83e1-6730f0377abc

import Definitions.hex_97.hex_86.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w12

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p9W12 = true := by decide +kernel
