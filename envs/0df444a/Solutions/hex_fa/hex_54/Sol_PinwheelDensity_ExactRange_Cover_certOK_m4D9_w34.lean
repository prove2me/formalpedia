-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w34
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:39:14.946524+00:00
-- url     : https://prove2.me/submissions/c5a9e9ef-abf0-4f68-b5b6-2b061bed4e33

import Definitions.hex_f1.hex_f0.Def_PinwheelDensity_ExactRange_Cert_m4D9_w34

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W34 = true := by decide +kernel
