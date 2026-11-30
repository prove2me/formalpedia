-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w85
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:16:09.361823+00:00
-- url     : https://prove2.me/submissions/13d5ae13-2936-440e-a7f6-32e44d9bc747

import Definitions.hex_6a.hex_86.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w85

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W85 = true := by decide +kernel
