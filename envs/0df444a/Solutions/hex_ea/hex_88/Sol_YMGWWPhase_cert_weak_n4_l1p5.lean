-- Prove2me | solution 1 for YMGWWPhase.cert_weak_n4_l1p5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:55:53.079964+00:00
-- url     : https://prove2.me/submissions/b1682afb-03c2-471e-a350-5c4832bb4320

import Definitions.hex_f4.hex_81.Def_GWWPhaseCerts_8CMRGR

open YMGWWPhase

theorem solution : weakCertValid 432975 432976 439492 873500 493001 470003 = true := by decide
