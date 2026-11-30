-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w31
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:11.547905+00:00
-- url     : https://prove2.me/submissions/5a36b0c5-5497-40a5-b75f-414803a99e64

import Definitions.hex_cd.hex_1f.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w31

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW31 = true := by decide +kernel
