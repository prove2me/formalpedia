-- Prove2me | solution 1 for GlobalTheory.TwoPoint.sum_rpow_le
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:45:12.86507+00:00
-- url     : https://prove2.me/submissions/19e996cb-d3d1-4916-8a05-c52cce1f315f

import Mathlib
noncomputable section
open NumberField Matrix

theorem solution (D : ℕ) :
    ∑ e ∈ Finset.Icc 1 D, (2 : ℝ) ^ (1 / (e : ℝ)) * e ≤ (((D + 2).choose 2 - 1 : ℕ) : ℝ) := by
  have key : ∀ e : ℕ, 1 ≤ e → (2 : ℝ) ^ (1 / (e : ℝ)) * e ≤ (e : ℝ) + 1 := by
    intro e he
    have hepos : (0 : ℝ) < e := by exact_mod_cast he
    have hb : (2 : ℝ) ≤ (1 + 1 / (e : ℝ)) ^ e := by
      have := one_add_mul_le_pow (a := 1 / (e : ℝ)) (by
        have : (0:ℝ) ≤ 1 / (e:ℝ) := by positivity
        linarith) e
      have h2 : (e : ℝ) * (1 / (e : ℝ)) = 1 := by field_simp
      linarith
    have h1 : (2 : ℝ) ^ (1 / (e : ℝ)) ≤ ((1 + 1 / (e : ℝ)) ^ e) ^ (1 / (e : ℝ)) :=
      Real.rpow_le_rpow (by norm_num) hb (by positivity)
    have h3 : ((1 + 1 / (e : ℝ)) ^ e) ^ (1 / (e : ℝ)) = 1 + 1 / (e : ℝ) := by
      rw [one_div]
      exact Real.pow_rpow_inv_natCast (by positivity) (by omega)
    rw [h3] at h1
    calc (2 : ℝ) ^ (1 / (e : ℝ)) * e ≤ (1 + 1 / (e : ℝ)) * e :=
          mul_le_mul_of_nonneg_right h1 hepos.le
      _ = (e : ℝ) + 1 := by field_simp
  have hsum : ∀ n : ℕ, ∑ e ∈ Finset.Icc 1 n, ((e : ℝ) + 1) + 1 = (((n + 2).choose 2 : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have : (n + 1 + 2).choose 2 = (n + 2).choose 1 + (n + 2).choose 2 := by
        rw [show n + 1 + 2 = (n + 2) + 1 by ring]
        exact Nat.choose_succ_succ (n + 2) 1
      rw [this, Nat.choose_one_right]
      push_cast
      linarith
  have hpos : 1 ≤ (D + 2).choose 2 := Nat.choose_pos (by omega)
  have hcast : (((D + 2).choose 2 - 1 : ℕ) : ℝ) = (((D + 2).choose 2 : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub hpos]; simp
  rw [hcast]
  have := hsum D
  calc ∑ e ∈ Finset.Icc 1 D, (2 : ℝ) ^ (1 / (e : ℝ)) * e
      ≤ ∑ e ∈ Finset.Icc 1 D, ((e : ℝ) + 1) :=
        Finset.sum_le_sum (fun e he => key e (Finset.mem_Icc.mp he).1)
    _ = _ := by linarith
