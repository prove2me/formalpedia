-- Prove2me | solution 1 for YMGWWPhase.cert_weak_n4_l1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:55:08.027106+00:00
-- url     : https://prove2.me/submissions/395b819f-a9de-4544-96d8-f62b89fa6678

import Definitions.hex_f4.hex_81.Def_GWWPhaseCerts_8CMRGR

open YMGWWPhase

theorem solution : weakCertValid 891380 891381 903426 1337434 293353 287682 = true := by decide
