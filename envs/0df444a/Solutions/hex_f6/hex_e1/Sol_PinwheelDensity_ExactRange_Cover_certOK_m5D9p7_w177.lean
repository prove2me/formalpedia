-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w177
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:45.527907+00:00
-- url     : https://prove2.me/submissions/93f468ab-0cf0-4a3d-b1ed-518f1d6c9a90

import Definitions.hex_bb.hex_a2.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w177

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W177 = true := by decide +kernel
