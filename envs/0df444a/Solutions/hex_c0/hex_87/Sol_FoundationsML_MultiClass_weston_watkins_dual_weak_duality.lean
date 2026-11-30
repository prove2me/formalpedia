-- Prove2me | solution 1 for FoundationsML.MultiClass.weston_watkins_dual_weak_duality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:28:21.026282+00:00
-- url     : https://prove2.me/submissions/cd90b0ee-a380-459d-9481-61ffb6ff2399

import Mathlib

open Finset

namespace WWDAux

lemma norm_sq_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {l : ℕ}
    (a : Fin l → ℝ) (x : Fin l → E) :
    ‖∑ i, a i • x i‖ ^ 2 = ∑ i, ∑ j, a i * a j * inner ℝ (x i) (x j) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [inner_smul_left, inner_smul_right]
  simp only [conj_trivial]; ring

end WWDAux

open WWDAux

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {l k : ℕ}
    (x : Fin l → E) (y : Fin l → Fin k) (C : ℝ)
    (w : Fin k → E) (b : Fin k → ℝ) (ξ : Fin l → Fin k → ℝ)
    (hξ : ∀ i m, m ≠ y i → 0 ≤ ξ i m)
    (hfeas : ∀ i m, m ≠ y i →
      inner ℝ (w m) (x i) + b m + 2 - ξ i m ≤ inner ℝ (w (y i)) (x i) + b (y i))
    (α : Fin l → Fin k → ℝ) (hαy : ∀ i, α i (y i) = 0)
    (hα0 : ∀ i m, 0 ≤ α i m) (hαC : ∀ i m, α i m ≤ C)
    (hαb : ∀ n, ∑ i, α i n = ∑ i, (if y i = n then 1 else 0) * ∑ m, α i m) :
    let A : Fin l → ℝ := fun i => ∑ m, α i m
    let c : Fin l → Fin k → ℝ := fun i n => if y i = n then 1 else 0
    let W : ℝ := 2 * ∑ i, ∑ m, α i m +
      ∑ i, ∑ j, (-(1 / 2) * c j (y i) * A i * A j +
        ∑ m, (α i m * α j (y i) - 1 / 2 * α i m * α j m)) * inner ℝ (x i) (x j)
    -- the dual objective is `2 Σ α - ½ Σₙ ‖Σᵢ (cᵢⁿ Aᵢ - αᵢⁿ) xᵢ‖²`
    W = 2 * ∑ i, ∑ m, α i m - 1 / 2 * ∑ n, ‖∑ i, (c i n * A i - α i n) • x i‖ ^ 2 ∧
    -- weak duality
    W ≤ 1 / 2 * ∑ m, ‖w m‖ ^ 2 + C * ∑ i, ∑ m, (if m = y i then 0 else ξ i m) := by
  intro A c W
  set u : Fin k → E := fun n => ∑ i, (c i n * A i - α i n) • x i with hu
  -- the identity for the quadratic part
  have hcc : ∀ i j, ∑ n, c i n * c j n = c j (y i) := by
    intro i j; simp only [c]; simp
    by_cases h : y i = y j
    · simp [h]
    · simp [h, Ne.symm h]
  have hca : ∀ i j, ∑ n, c i n * α j n = α j (y i) := by
    intro i j; simp only [c]; simp
  have hac : ∀ i j, ∑ n, α i n * c j n = α i (y j) := by
    intro i j; simp only [c]; simp [mul_comm]
  have hcoef : ∀ i j, ∑ n, (c i n * A i - α i n) * (c j n * A j - α j n) =
      c j (y i) * A i * A j - A i * α j (y i) - A j * α i (y j) + ∑ n, α i n * α j n := by
    intro i j
    have e : ∀ n, (c i n * A i - α i n) * (c j n * A j - α j n) =
        (c i n * c j n) * (A i * A j) - A i * (c i n * α j n) - A j * (α i n * c j n) +
          α i n * α j n := fun n => by ring
    simp_rw [e, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hcc, hca, hac]
    ring
  have hnorm : ∑ n, ‖u n‖ ^ 2 = ∑ i, ∑ j,
      (c j (y i) * A i * A j - A i * α j (y i) - A j * α i (y j) + ∑ n, α i n * α j n) *
        inner ℝ (x i) (x j) := by
    simp only [hu, norm_sq_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← hcoef, sum_mul]
  have hswap : ∑ i, ∑ j, A j * α i (y j) * inner ℝ (x i) (x j) =
      ∑ i, ∑ j, A i * α j (y i) * inner ℝ (x i) (x j) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [real_inner_comm]
  have hW : W = 2 * ∑ i, ∑ m, α i m - 1 / 2 * ∑ n, ‖u n‖ ^ 2 := by
    rw [hnorm]
    simp only [W]
    have e1 : ∀ i j, (-(1 / 2) * c j (y i) * A i * A j +
        ∑ m, (α i m * α j (y i) - 1 / 2 * α i m * α j m)) * inner ℝ (x i) (x j) =
        -(1 / 2) * ((c j (y i) * A i * A j - A i * α j (y i) - A j * α i (y j) +
          ∑ n, α i n * α j n) * inner ℝ (x i) (x j)) +
        (1 / 2) * (A i * α j (y i) * inner ℝ (x i) (x j)) +
        (-(1 / 2)) * (A j * α i (y j) * inner ℝ (x i) (x j)) := by
      intro i j
      have : ∑ m, (α i m * α j (y i) - 1 / 2 * α i m * α j m) =
          A i * α j (y i) - 1 / 2 * ∑ n, α i n * α j n := by
        simp only [A, sum_sub_distrib, ← sum_mul, mul_sum]
        refine congrArg₂ _ rfl (sum_congr rfl fun n _ => by ring)
      rw [this]; ring
    simp_rw [e1, sum_add_distrib, ← mul_sum]
    rw [hswap]
    ring
  refine ⟨hW, ?_⟩
  rw [hW]
  -- Lagrangian lower bound
  have hlag : ∀ i m, 0 ≤ α i m * (inner ℝ (w (y i)) (x i) + b (y i) -
      (inner ℝ (w m) (x i) + b m) - 2 + (if m = y i then 0 else ξ i m)) := by
    intro i m
    by_cases hm : m = y i
    · rw [hm, hαy]; simp
    · rw [if_neg hm]; exact mul_nonneg (hα0 i m) (by linarith [hfeas i m hm])
  have hslack : ∀ i m, α i m * (if m = y i then 0 else ξ i m) ≤ C * (if m = y i then 0 else ξ i m) := by
    intro i m
    by_cases hm : m = y i
    · simp [hm]
    · rw [if_neg hm]; exact mul_le_mul_of_nonneg_right (hαC i m) (hξ i m hm)
  -- the bias terms cancel
  have hbias : ∑ i, ∑ m, α i m * (b (y i) - b m) = 0 := by
    have h1 : ∑ i, ∑ m, α i m * b (y i) = ∑ n, b n * ∑ i, c i n * A i := by
      have : ∀ i, ∑ m, α i m * b (y i) = ∑ n, b n * (c i n * A i) := by
        intro i
        simp only [c, A, ← sum_mul]
        simp [mul_comm]
      simp_rw [this]; rw [sum_comm]; simp_rw [← mul_sum]
    have h2 : ∑ i, ∑ m, α i m * b m = ∑ n, b n * ∑ i, α i n := by
      rw [sum_comm]; simp_rw [mul_sum]; refine sum_congr rfl fun n _ => ?_
      refine sum_congr rfl fun i _ => by ring
    simp_rw [mul_sub, sum_sub_distrib]
    rw [h1, h2]
    simp_rw [hαb]
    simp [c, A, sub_self]
  -- the weight terms
  have hwt : ∑ i, ∑ m, α i m * (inner ℝ (w (y i)) (x i) - inner ℝ (w m) (x i)) =
      ∑ n, inner ℝ (w n) (u n) := by
    have h1 : ∀ i, ∑ m, α i m * inner ℝ (w (y i)) (x i) =
        ∑ n, (c i n * A i) * inner ℝ (w n) (x i) := by
      intro i
      simp only [c, A, ← sum_mul]
      simp
    have h2 : ∑ i, ∑ n, (c i n * A i - α i n) * inner ℝ (w n) (x i) =
        ∑ n, inner ℝ (w n) (u n) := by
      rw [sum_comm]
      refine sum_congr rfl fun n _ => ?_
      simp only [hu, inner_sum, inner_smul_right]
    rw [← h2]
    refine sum_congr rfl fun i _ => ?_
    simp_rw [mul_sub, sum_sub_distrib, h1, sub_mul, sum_sub_distrib]
  -- completing the square
  have hsq : ∀ n, 2 * inner ℝ (w n) (u n) ≤ ‖w n‖ ^ 2 + ‖u n‖ ^ 2 := by
    intro n
    have := norm_sub_sq_real (w n) (u n)
    nlinarith [sq_nonneg ‖w n - u n‖]
  have hsum_lag := sum_nonneg fun i (_ : i ∈ univ) => sum_nonneg fun m (_ : m ∈ univ) => hlag i m
  have hsum_sl : ∑ i, ∑ m, α i m * (if m = y i then 0 else ξ i m) ≤
      C * ∑ i, ∑ m, (if m = y i then 0 else ξ i m) := by
    rw [mul_sum]; refine sum_le_sum fun i _ => ?_
    rw [mul_sum]; exact sum_le_sum fun m _ => hslack i m
  have hexp : ∑ i, ∑ m, α i m * (inner ℝ (w (y i)) (x i) + b (y i) -
      (inner ℝ (w m) (x i) + b m) - 2 + (if m = y i then 0 else ξ i m)) =
      ∑ i, ∑ m, α i m * (inner ℝ (w (y i)) (x i) - inner ℝ (w m) (x i)) +
      ∑ i, ∑ m, α i m * (b (y i) - b m) - 2 * ∑ i, ∑ m, α i m +
      ∑ i, ∑ m, α i m * (if m = y i then 0 else ξ i m) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun m _ => by ring
  rw [hexp, hwt, hbias] at hsum_lag
  have hsq' := sum_le_sum fun n (_ : n ∈ univ) => hsq n
  rw [← mul_sum, sum_add_distrib] at hsq'
  linarith
