-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w79
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:26:49.430063+00:00
-- url     : https://prove2.me/submissions/b664686b-12c1-45cf-9ac5-1fe62a5a96e5

import Definitions.hex_cd.hex_fb.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w79

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W79 = true := by decide +kernel
