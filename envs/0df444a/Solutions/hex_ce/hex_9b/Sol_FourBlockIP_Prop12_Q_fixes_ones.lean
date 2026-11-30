-- Prove2me | solution 1 for FourBlockIP.Prop12.Q_fixes_ones
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:20:22.321961+00:00
-- url     : https://prove2.me/submissions/42676a9c-f5af-45e0-afa4-18625020dc23

import Mathlib

theorem solution {R V : Type} [Ring R] [AddCommGroup V] [Module R V] (S : R) (v : V)
    (hS : S • v = v) (k : ℕ) (hk : Odd k) :
    (∑ i ∈ Finset.range k, (-S) ^ i) • v = v := by
  have hpow : ∀ i : ℕ, ((-S) ^ i) • v = ((-1 : ℤ) ^ i) • v := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, mul_smul, neg_smul, hS, smul_neg, ih, pow_succ]
      simp [mul_comm]
  rw [Finset.sum_smul, Finset.sum_congr rfl (fun i _ => hpow i), ← Finset.sum_smul]
  obtain ⟨j, rfl⟩ := hk
  have hsum : ∀ j : ℕ, ∑ i ∈ Finset.range (2 * j + 1), (-1 : ℤ) ^ i = 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ih]
      rw [pow_succ, pow_succ, show 2 * j + 1 = 2 * j + 1 by rfl, pow_add, pow_mul]
      norm_num
  rw [hsum]; simp
