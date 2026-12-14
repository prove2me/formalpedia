-- Prove2me | solution 1 for CongestionTaxes.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:14:04.078532+00:00
-- url     : https://prove2.me/submissions/573c42e3-76a1-4467-a4d2-0e2bc1fca280

import Mathlib
import Definitions.hex_ab.hex_bc.Def_CongestionTaxes_gRatio

open CongestionTaxes Finset

private noncomputable def poissonW (v : ℝ) (i : ℕ) : ℝ :=
  v ^ i / (i.factorial : ℝ)

private lemma poissonW_pos {v : ℝ} (hv : 0 < v) (i : ℕ) : 0 < poissonW v i :=
  div_pos (pow_pos hv i) (by exact_mod_cast Nat.factorial_pos i)

private lemma poissonW_succ (v : ℝ) (i : ℕ) :
    ((i : ℝ) + 1) * poissonW v (i + 1) = v * poissonW v i := by
  unfold poissonW
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  field_simp

private noncomputable def partialW (f : ℕ → ℝ) (v : ℝ) (x : ℕ) : ℝ :=
  ∑ i ∈ range (x + 1), f i * poissonW v i

-- The numerator uses f = c, and the denominator uses the constant function 1.
private noncomputable def ratioPart (f : ℕ → ℝ) (v : ℝ) (x : ℕ) : ℝ :=
  ((x : ℝ) - v) * partialW f v x + v * poissonW v x * f x

private lemma ratioPart_eq (f : ℕ → ℝ) (v : ℝ) (x : ℕ) :
    ratioPart f v x =
      ∑ i ∈ range (x + 1), ((x : ℝ) * f i - (i : ℝ) * f (i - 1)) * poissonW v i := by
  have shift : (∑ i ∈ range (x + 1), (i : ℝ) * f (i - 1) * poissonW v i) =
      v * (partialW f v x - f x * poissonW v x) := by
    unfold partialW
    rw [sum_range_succ', sum_range_succ, add_sub_cancel_right, mul_sum]
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel, Nat.cast_succ]
    apply sum_congr rfl
    intro i _
    rw [mul_right_comm, poissonW_succ]
    ring
  simp_rw [sub_mul]
  rw [sum_sub_distrib, shift]
  simp_rw [mul_assoc]
  rw [← mul_sum]
  unfold ratioPart partialW
  ring

private lemma ratioPart_one (v : ℝ) (x : ℕ) :
    ratioPart (fun _ => 1) v x =
      ∑ i ∈ range (x + 1), ((x : ℝ) - (i : ℝ)) * poissonW v i := by
  simp only [ratioPart_eq, mul_one]

private lemma ratioPart_pos {v : ℝ} (hv : 0 < v) {x : ℕ} (hx : 1 ≤ x) :
    0 < ratioPart (fun _ => 1) v x := by
  rw [ratioPart_one]
  refine sum_pos' (fun i hi => mul_nonneg (sub_nonneg.mpr ?_) (poissonW_pos hv i).le)
    ⟨0, mem_range.mpr (Nat.succ_pos x), ?_⟩
  · exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
  · rw [Nat.cast_zero, sub_zero]
    exact mul_pos (Nat.cast_pos.mpr hx) (poissonW_pos hv 0)

private lemma gRatio_parts (c : ℕ → ℝ) (h0 : c 0 = 0) (v : ℝ) (x : ℕ) :
    gRatio c x v = ratioPart c v x / ratioPart (fun _ => 1) v x := by
  unfold gRatio
  rw [ratioPart_eq, ratioPart_one]
  congr 1
  · have hset : range (x + 1) = insert 0 (Icc 1 x) := by
      ext i
      simp only [mem_range, mem_insert, mem_Icc]
      omega
    rw [hset, sum_insert (by simp)]
    simp only [h0, Nat.cast_zero, zero_mul, mul_zero, sub_zero, zero_add]
    apply sum_congr rfl
    intro i _
    unfold poissonW
    ring
  · apply sum_congr rfl
    intro i _
    unfold poissonW
    ring

private lemma ratioPart_succ (f : ℕ → ℝ) (v : ℝ) (x : ℕ) :
    ratioPart f v (x + 1) = ratioPart f v x + partialW f v x +
      v * poissonW v x * (f (x + 1) - f x) := by
  have h : partialW f v (x + 1) = partialW f v x + f (x + 1) * poissonW v (x + 1) := by
    unfold partialW
    rw [sum_range_succ]
  unfold ratioPart
  rw [h, Nat.cast_succ, ← poissonW_succ v x]
  ring

private lemma convex_bound (c : ℕ → ℝ)
    (hconv : ∀ x : ℕ, 2 * c (x + 1) ≤ c (x + 2) + c x) {i x : ℕ} (hi : i ≤ x) :
    c x - c i ≤ ((x : ℝ) - i) * (c (x + 1) - c x) := by
  induction x, hi using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hstep : c (j + 1) - c j ≤ c (j + 1 + 1) - c (j + 1) := by
      linarith only [hconv j]
    have hl : (0 : ℝ) ≤ (j : ℝ) + 1 - i := sub_nonneg.mpr (by exact_mod_cast Nat.le_succ_of_le hj)
    rw [Nat.cast_succ]
    linarith only [ih, mul_le_mul_of_nonneg_left hstep hl]

theorem solution (c : ℕ → ℝ) (h0 : c 0 = 0) (hnn : ∀ x, 0 ≤ c x)
    (hconv : ∀ x : ℕ, 2 * c (x + 1) ≤ c (x + 2) + c x) (v : ℝ) (hv : 0 < v) (x : ℕ)
    (hx : 1 ≤ x) : gRatio c x v ≤ gRatio c (x + 1) v := by
  have _ := hnn -- The comparison only needs convexity and the value at zero.
  have bound : 0 ≤ partialW c v x + ratioPart (fun _ => 1) v x * (c (x + 1) - c x) -
      partialW (fun _ => 1) v x * c x := by
    rw [sub_nonneg, ratioPart_one]
    unfold partialW
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have h := convex_bound c hconv (Nat.le_of_lt_succ (mem_range.mp hi))
    linarith only [mul_le_mul_of_nonneg_right h (poissonW_pos hv i).le]
  rw [gRatio_parts c h0, gRatio_parts c h0]
  apply (div_le_div_iff₀ (ratioPart_pos hv hx) (ratioPart_pos hv (Nat.succ_pos x))).mpr
  rw [ratioPart_succ, ratioPart_succ, ← sub_nonneg]
  convert mul_nonneg (mul_pos hv (poissonW_pos hv x)).le bound using 1
  unfold ratioPart
  ring
