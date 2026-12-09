-- Prove2me | solution 1 for ConjDurParseval.zeta_sum_orthogonality
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T08:23:06.918819+00:00
-- url     : https://prove2.me/submissions/3e5cfcb9-99f9-4c08-87ef-1e7065afda58

import Definitions.hex_99.hex_b1.Def_conj_dur2_parseval
import Mathlib
open ConjDurParseval

theorem solution (n : Nat) [NeZero n] (j : Nat) :
    (∑ t : ZMod n, (zeta n) ^ (j * t.val)) = if (zeta n) ^ j = 1 then (n : ℂ) else 0 := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have hzn : (zeta n) ^ n = 1 := by
    unfold zeta
    rw [← Complex.exp_nat_mul]
    have : (n : ℂ) * ((2 * Real.pi / n : ℂ) * Complex.I) = 2 * Real.pi * Complex.I := by
      field_simp
    rw [this, Complex.exp_two_pi_mul_I]
  have hsum : (∑ t : ZMod n, (zeta n) ^ (j * t.val)) = ∑ k ∈ Finset.range n, ((zeta n) ^ j) ^ k := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := NeZero.ne n; omega⟩
    rw [← Fin.sum_univ_eq_sum_range (fun k => ((zeta (m + 1)) ^ j) ^ k)]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [← pow_mul]
    rfl
  rw [hsum]
  split_ifs with h
  · simp [h]
  · have hq : ((zeta n) ^ j) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hzn, one_pow]
    rw [geom_sum_eq h, hq, sub_self, zero_div]
