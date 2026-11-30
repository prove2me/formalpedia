-- Prove2me | solution 1 for TaoFivePrimes.rh_verified_block_135_1e3
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-20T23:56:01.432546+00:00
-- url     : https://prove2.me/submissions/bba5353d-eb99-4c7d-b4d5-946083b1e990

import Theorems.hex_df.hex_d6.Thm_AlpoGeChallenge_LFunction_eq_zero_re_of_isPrimitive

theorem solution (s : ℂ) (hs : riemannZeta s = 0) (h0 : 0 < s.re)
    (h1 : s.re < 1) (ha : (135:ℝ) ≤ s.im) (hb : s.im ≤ 10^3) : s.re = 1/2 :=
  AlpoGeChallenge.LFunction_eq_zero_re_of_isPrimitive 1 1
    DirichletCharacter.isPrimitive_one_level_one s h0 h1
    (by rw [DirichletCharacter.LFunction_modOne_eq]; exact hs)
