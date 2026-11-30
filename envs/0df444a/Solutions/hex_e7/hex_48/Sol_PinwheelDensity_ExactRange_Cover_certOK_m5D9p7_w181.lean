-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w181
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:55.77063+00:00
-- url     : https://prove2.me/submissions/a6767fcc-d887-4a18-830f-8934a7f48d3d

import Definitions.hex_0b.hex_fd.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w181

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W181 = true := by decide +kernel
