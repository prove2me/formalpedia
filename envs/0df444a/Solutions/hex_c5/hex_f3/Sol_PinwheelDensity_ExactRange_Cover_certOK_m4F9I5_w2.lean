-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:39.473448+00:00
-- url     : https://prove2.me/submissions/b8d0a567-78df-48d6-8395-73fe5de4fee4

import Definitions.hex_5c.hex_c2.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I5W2 = true := by decide +kernel
