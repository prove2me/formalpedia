-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w87
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:48.238823+00:00
-- url     : https://prove2.me/submissions/68a33c28-1b76-42a0-bfe6-892a4a2647b3

import Definitions.hex_4d.hex_91.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w87

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W87 = true := by decide +kernel
