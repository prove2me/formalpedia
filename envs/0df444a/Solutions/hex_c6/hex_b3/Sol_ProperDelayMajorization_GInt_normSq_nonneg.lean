-- Prove2me | solution 1 for ProperDelayMajorization.GInt.normSq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:14:42.797012+00:00
-- url     : https://prove2.me/submissions/768a6610-b0ca-45b4-9f2e-2b7903342ba5

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM
import Theorems.hex_3e.hex_54.Thm_ProperDelayMajorization_int_sq_nonneg

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem solution (z : GInt) : 0 ≤ z.normSq := by
  unfold normSq
  have h1 : 0 ≤ z.re * z.re := int_sq_nonneg z.re
  have h2 : 0 ≤ z.im * z.im := int_sq_nonneg z.im
  omega
