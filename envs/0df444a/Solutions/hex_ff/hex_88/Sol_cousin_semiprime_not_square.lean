-- Prove2me | solution 1 for cousin_semiprime_not_square
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T22:40:46.644832+00:00
-- url     : https://prove2.me/submissions/48e7e8f5-e945-4138-946d-bcf95504f7c6

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_5f.hex_57.Thm_gap_semiprime_not_square

theorem solution (n : ℕ) (h : IsCousinSemiprime n) :
    ¬∃ x, x ^ 2 = n :=
  gap_semiprime_not_square 4 n (by norm_num) ((gap_semiprime_four_iff n).mp h)
