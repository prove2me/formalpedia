-- Prove2me | solution 1 for ProperDelayMajorization.Herm2.spreadSq_ge_four_offdiag
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:18:57.278414+00:00
-- url     : https://prove2.me/submissions/f6b662c7-e790-4b3e-aabd-62c5f14b73b5

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM
import Theorems.hex_3e.hex_54.Thm_ProperDelayMajorization_int_sq_nonneg

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem solution (Q : Herm2) :
    4 * Q.b.normSq ≤ Q.spreadSq := by
  unfold spreadSq
  have h : 0 ≤ (Q.a - Q.c) * (Q.a - Q.c) := int_sq_nonneg (Q.a - Q.c)
  omega
