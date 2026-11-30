-- Prove2me | solution 1 for cousin_semiprime_divisors
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T21:57:14.962036+00:00
-- url     : https://prove2.me/submissions/405b15ed-e00e-4f9c-80b8-1b591e878767

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_08.hex_69.Thm_gap_semiprime_divisors
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff

theorem solution (n : ℕ) (h : IsCousinSemiprime n) :
    ∃ p, p.Prime ∧ (p + 4).Prime ∧ n = p * (p + 4) ∧
      n.divisors = {1, p, p + 4, n} :=
  gap_semiprime_divisors 4 n (by norm_num) ((gap_semiprime_four_iff n).mp h)
