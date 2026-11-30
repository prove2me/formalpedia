-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:59:55.062138+00:00
-- url     : https://prove2.me/submissions/7645037d-6c17-4e1e-aef8-a99c98203eaa

import Definitions.hex_96.hex_78.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w6

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW6 = true := by decide +kernel
