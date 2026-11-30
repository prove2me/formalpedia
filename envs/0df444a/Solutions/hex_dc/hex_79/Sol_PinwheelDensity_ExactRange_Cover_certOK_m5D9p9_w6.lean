-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:09:49.531134+00:00
-- url     : https://prove2.me/submissions/344f41bb-3e93-4cd7-b345-a0b312191f93

import Definitions.hex_3d.hex_6b.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w6

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p9W6 = true := by decide +kernel
