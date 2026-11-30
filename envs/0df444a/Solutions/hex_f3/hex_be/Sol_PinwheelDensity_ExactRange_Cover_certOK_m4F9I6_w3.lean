-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:01.645051+00:00
-- url     : https://prove2.me/submissions/c3b409ff-b3db-4749-bae9-2dffd9ad4021

import Definitions.hex_56.hex_76.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w3

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W3 = true := by decide +kernel
