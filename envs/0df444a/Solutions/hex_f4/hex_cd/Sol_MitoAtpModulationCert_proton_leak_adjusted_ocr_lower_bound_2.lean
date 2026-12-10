-- Prove2me | solution 2 for MitoAtpModulationCert.proton_leak_adjusted_ocr_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:02:09.6569+00:00
-- url     : https://prove2.me/submissions/124090cf-5f8a-4cbc-80d6-f26c7a95f48b

import Mathlib
theorem solution (J_coupled J_leak J_total dJ : Int)
    (hSum : J_total = J_coupled + J_leak)
    (hLeak : 4 * J_leak <= J_total)
    (hBoost : 10 * dJ = J_coupled) :
    3 * J_total <= 4 * J_coupled /\
    3 * J_total <= 40 * dJ := by
  omega
