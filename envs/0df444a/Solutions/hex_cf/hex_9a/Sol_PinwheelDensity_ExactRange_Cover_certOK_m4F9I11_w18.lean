-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I11_w18
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:17.172462+00:00
-- url     : https://prove2.me/submissions/7212dac1-ab5c-445e-9996-110034e6f839

import Definitions.hex_fa.hex_ac.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w18

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I11W18 = true := by decide +kernel
