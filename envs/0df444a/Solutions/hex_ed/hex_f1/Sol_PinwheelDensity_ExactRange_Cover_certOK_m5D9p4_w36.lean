-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w36
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:30:35.673461+00:00
-- url     : https://prove2.me/submissions/2cd12803-5ae3-4dd0-a7c7-5260d5330b07

import Definitions.hex_5f.hex_56.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w36

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W36 = true := by decide +kernel
