-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:31:09.390968+00:00
-- url     : https://prove2.me/submissions/2d0605ed-bade-403f-86d3-415d53a9c555

import Definitions.hex_bb.hex_33.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w3

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW3 = true := by decide +kernel
