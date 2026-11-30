-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w42
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:02:18.927601+00:00
-- url     : https://prove2.me/submissions/2a537b69-068d-4e71-b6ea-0d2f2ee9592e

import Definitions.hex_63.hex_34.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w42

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5W42 = true := by decide +kernel
