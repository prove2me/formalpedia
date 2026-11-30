-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w31
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:22.446143+00:00
-- url     : https://prove2.me/submissions/bc26e54c-7054-408f-87a3-28061befeaad

import Definitions.hex_7f.hex_28.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w31

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W31 = true := by decide +kernel
