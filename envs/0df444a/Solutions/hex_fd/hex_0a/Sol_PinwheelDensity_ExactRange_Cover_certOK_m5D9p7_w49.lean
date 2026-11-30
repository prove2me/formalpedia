-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w49
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:51.921774+00:00
-- url     : https://prove2.me/submissions/9af21428-0357-4112-ba5c-2bf3bcce61af

import Definitions.hex_af.hex_7f.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w49

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W49 = true := by decide +kernel
