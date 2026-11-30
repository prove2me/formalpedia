-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:34:16.058158+00:00
-- url     : https://prove2.me/submissions/ebac7ec7-f7bf-4e1d-8ba5-254287875e7f

import Definitions.hex_69.hex_01.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w7

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW7 = true := by decide +kernel
