-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w69
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:13:00.688877+00:00
-- url     : https://prove2.me/submissions/05b59ea1-cb9e-4a89-bf97-34d00fa366f2

import Definitions.hex_a3.hex_1c.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w69

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W69 = true := by decide +kernel
