-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:11.423858+00:00
-- url     : https://prove2.me/submissions/d2b3d2b7-6598-44e9-abd0-8e0c586f5aca

import Definitions.hex_bb.hex_33.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w3

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW3 = true := by decide +kernel
