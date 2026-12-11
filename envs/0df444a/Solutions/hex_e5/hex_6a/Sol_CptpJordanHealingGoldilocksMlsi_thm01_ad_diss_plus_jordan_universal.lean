-- Prove2me | solution 1 for CptpJordanHealingGoldilocksMlsi.thm01_ad_diss_plus_jordan_universal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:00:01.206734+00:00
-- url     : https://prove2.me/submissions/5e47e1f6-f1e9-4585-98f5-d7381cad5c24

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution (N : Int) :
    (4 + 2 * (N - 2) = 2 * N) ∧
    (2 + (N - 2) = N) ∧
    (4 + (-2) = 2) := by
  omega
