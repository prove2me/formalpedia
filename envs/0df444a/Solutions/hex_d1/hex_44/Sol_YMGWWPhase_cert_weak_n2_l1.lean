-- Prove2me | solution 1 for YMGWWPhase.cert_weak_n2_l1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:54:51.266107+00:00
-- url     : https://prove2.me/submissions/acccb94e-bd26-4e78-8272-9b5cd8a590f7

import Definitions.hex_f4.hex_81.Def_GWWPhaseCerts_8CMRGR

open YMGWWPhase

theorem solution : weakCertValid 870204 870205 903426 1298967 310637 287682 = true := by decide
