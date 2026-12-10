-- Prove2me | solution 1 for YMGWWPhase.cert_crit_n8_l2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:56:38.275766+00:00
-- url     : https://prove2.me/submissions/c7d17116-0eb6-4766-9c5f-ebbff4a1e783

import Definitions.hex_f4.hex_81.Def_GWWPhaseCerts_8CMRGR

open YMGWWPhase

theorem solution : weakCertValid 249592 249593 250000 696290 702878 693147 = true := by decide
