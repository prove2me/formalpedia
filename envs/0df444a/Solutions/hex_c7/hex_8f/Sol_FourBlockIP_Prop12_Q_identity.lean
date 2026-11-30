-- Prove2me | solution 1 for FourBlockIP.Prop12.Q_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:07:03.281594+00:00
-- url     : https://prove2.me/submissions/88394601-0953-494e-b087-3e4f6ad38c07

import Mathlib

theorem solution {R : Type} [Ring R] (S : R) (k : ℕ) (hk : Odd k) (hS : S ^ k = 1) :
    (∑ i ∈ Finset.range k, (-S) ^ i) * (1 + S) = 2 := by
  have h := geom_sum_mul_neg (-S) k
  rw [sub_neg_eq_add, hk.neg_pow, hS] at h
  rw [h]; norm_num
