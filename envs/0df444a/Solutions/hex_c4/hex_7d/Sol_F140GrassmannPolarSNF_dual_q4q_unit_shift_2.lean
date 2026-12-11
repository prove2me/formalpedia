-- Prove2me | solution 2 for F140GrassmannPolarSNF.dual_q4q_unit_shift
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T22:48:50.670422+00:00
-- url     : https://prove2.me/submissions/3ab1dce7-6ad6-4457-a375-dd4dd2adf9a7

import Theorems.hex_1e.hex_d2.Thm_F140GrassmannPolarSNF_dual_q4q_split_identity

open F140GrassmannPolarSNF

theorem solution (q : Int) :
    2 * (q * q + 1) + q * (q - 1) * (q - 1) = q * (q * q + 1) + 2 := by
  have h := dual_q4q_split_identity q
  omega
