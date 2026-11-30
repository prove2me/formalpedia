-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w28
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:29.162607+00:00
-- url     : https://prove2.me/submissions/b78e9b00-a858-4af7-be11-b64e8951c81d

import Definitions.hex_f9.hex_5a.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w28

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W28 = true := by decide +kernel
