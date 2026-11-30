-- Prove2me | solution 1 for ProConChoice.Rational.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T11:40:15.24536+00:00
-- url     : https://prove2.me/submissions/b02bf399-c724-481f-8563-57141de362bd

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field

namespace ProConChoice.Rational

open Finset

/-- Rank-one transport block: `x i * u j / Σ u` has margins `x`, `u` and lies in `[0, x i]`. -/
lemma tc_block {m n : ℕ} (x : Fin m → ℝ) (u : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hu : ∀ j, 0 ≤ u j) (hs : ∑ i, x i = ∑ j, u j) :
    (∀ i, ∑ j, x i * u j / ∑ k, u k = x i) ∧ (∀ j, ∑ i, x i * u j / ∑ k, u k = u j) ∧
      (∀ i j, 0 ≤ x i * u j / ∑ k, u k ∧ x i * u j / ∑ k, u k ≤ x i) := by
  rcases (sum_nonneg fun j _ => hu j : 0 ≤ ∑ k, u k).eq_or_lt with hU | hU
  · have hu0 : ∀ j, u j = 0 := fun j =>
      (sum_eq_zero_iff_of_nonneg (fun j _ => hu j)).1 hU.symm j (mem_univ j)
    have hx0 : ∀ i, x i = 0 := fun i =>
      (sum_eq_zero_iff_of_nonneg (fun i _ => hx i)).1 (hs.trans hU.symm) i (mem_univ i)
    refine ⟨fun i => ?_, fun j => ?_, fun i j => ?_⟩ <;> simp [hu0, hx0]
  · refine ⟨fun i => ?_, fun j => ?_, fun i j => ⟨?_, ?_⟩⟩
    · rw [← sum_div, ← mul_sum]; field_simp
    · rw [← sum_div, ← sum_mul, hs]; field_simp
    · exact div_nonneg (mul_nonneg (hx i) (hu j)) hU.le
    · rw [div_le_iff₀ hU]
      exact mul_le_mul_of_nonneg_left (single_le_sum (fun k _ => hu k) (mem_univ j)) (hx i)

/-- Difference of two rank-one blocks with row data `x, y ∈ [0,1]` and column data `u, v`. -/
lemma tc_core {m n : ℕ} (r : Fin m → ℝ) (c : Fin n → ℝ) (x y : Fin m → ℝ) (u v : Fin n → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (hy0 : ∀ i, 0 ≤ y i) (hy1 : ∀ i, y i ≤ 1)
    (hu0 : ∀ j, 0 ≤ u j) (hv0 : ∀ j, 0 ≤ v j)
    (hxy : ∀ i, x i - y i = r i) (huv : ∀ j, u j - v j = c j)
    (hxu : ∑ i, x i = ∑ j, u j) (hyv : ∑ i, y i = ∑ j, v j) :
    ∃ A : Matrix (Fin m) (Fin n) ℝ,
      (∀ i, ∑ j, A i j = r i) ∧ (∀ j, ∑ i, A i j = c j) ∧
        (∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) ∧ (∀ j, ∑ i, |A i j| ≤ u j + v j) := by
  obtain ⟨h1r, h1c, h1b⟩ := tc_block x u hx0 hu0 hxu
  obtain ⟨h2r, h2c, h2b⟩ := tc_block y v hy0 hv0 hyv
  refine ⟨fun i j => x i * u j / ∑ k, u k - y i * v j / ∑ k, v k, fun i => ?_, fun j => ?_,
    fun i j => ?_, fun j => ?_⟩
  · rw [sum_sub_distrib, h1r, h2r, hxy]
  · rw [sum_sub_distrib, h1c, h2c, huv]
  · have := h1b i j; have := h2b i j; have := hx1 i; have := hy1 i
    constructor <;> linarith
  · calc ∑ i, |x i * u j / ∑ k, u k - y i * v j / ∑ k, v k|
        ≤ ∑ i, (x i * u j / ∑ k, u k + y i * v j / ∑ k, v k) := by
          refine sum_le_sum fun i _ => ?_
          have := h1b i j; have := h2b i j
          exact abs_le.2 ⟨by linarith, by linarith⟩
      _ = u j + v j := by rw [sum_add_distrib, h1c, h2c]

lemma tc_pn (a : ℝ) : max a 0 - max (-a) 0 = a ∧ max a 0 + max (-a) 0 = |a| := by
  rcases le_total 0 a with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; constructor <;> ring
  · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; constructor <;> ring

end ProConChoice.Rational

open Finset ProConChoice.Rational

theorem solution (m n : ℕ) (hn : 0 < n) (r : Fin m → ℝ) (c : Fin n → ℝ)
    (hr : ∀ i, -1 ≤ r i ∧ r i ≤ 1) (hc : ∀ j, -(m : ℝ) ≤ c j ∧ c j ≤ m)
    (hsum : ∑ i, r i = ∑ j, c j)
    (hbound : ∑ i, |r i| + ∑ j, |c j| ≤ 2 * (m : ℝ)) :
    ∃ A : Matrix (Fin m) (Fin n) ℝ,
      (∀ i, ∑ j, A i j = r i) ∧ (∀ j, ∑ i, A i j = c j) ∧
      (∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) ∧
      (∀ j, ∑ i, |A i j| ≤ |c j| + max 0 ((∑ i, |r i| - ∑ j', |c j'|) / n)) := by
  obtain ⟨P, hP⟩ : ∃ P, P = ∑ i, max (r i) 0 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = ∑ i, max (-r i) 0 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ j, max (c j) 0 := ⟨_, rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N', N' = ∑ j, max (-c j) 0 := ⟨_, rfl⟩
  have hRabs : ∑ i, |r i| = P + N := by
    rw [hP, hN, ← sum_add_distrib]; exact sum_congr rfl fun i _ => (tc_pn (r i)).2.symm
  have hRsum : ∑ i, r i = P - N := by
    rw [hP, hN, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => (tc_pn (r i)).1.symm
  have hCabs : ∑ j, |c j| = Q + N' := by
    rw [hQ, hN', ← sum_add_distrib]; exact sum_congr rfl fun j _ => (tc_pn (c j)).2.symm
  have hCsum : ∑ j, c j = Q - N' := by
    rw [hQ, hN', ← sum_sub_distrib]; exact sum_congr rfl fun j _ => (tc_pn (c j)).1.symm
  have hRle : ∑ i, |r i| ≤ m := by
    simpa using sum_le_sum fun i (_ : i ∈ univ) => (abs_le.2 (hr i) : |r i| ≤ 1)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  -- excess on the column side (`e`) and on the row side (`dp`)
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = max (-(P - Q)) 0 := ⟨_, rfl⟩
  obtain ⟨dp, hdp⟩ : ∃ dp : ℝ, dp = max (P - Q) 0 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = m - ∑ i, |r i| := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by linarith
  have he0 : 0 ≤ e := he ▸ le_max_right _ _
  have hes : e ≤ s := by
    rw [he]; refine max_le ?_ hs0
    rw [hRsum, hCsum] at hsum; rw [hRabs, hCabs] at hbound; rw [hs, hRabs]; linarith
  have hed : dp - e = P - Q := by rw [hdp, he]; exact (tc_pn (P - Q)).1
  have hdp0 : 0 ≤ dp := hdp ▸ le_max_right _ _
  have hq0 : 0 ≤ e / s := div_nonneg he0 hs0
  have hq1 : e / s ≤ 1 := div_le_one_of_le₀ hes hs0
  have ht : ∑ i, (1 - |r i|) * (e / s) = e := by
    rw [← sum_mul]
    have : ∑ i, (1 - |r i|) = s := by simp [sum_sub_distrib, hs]
    rw [this]
    rcases hs0.eq_or_lt with h | h
    · rw [← h] at hes ⊢; simp; linarith
    · field_simp
  have hdn : ∑ _j : Fin n, dp / n = dp := by simp; field_simp
  obtain ⟨A, hA1, hA2, hA3, hA4⟩ := tc_core r c
    (fun i => max (r i) 0 + (1 - |r i|) * (e / s)) (fun i => max (-r i) 0 + (1 - |r i|) * (e / s))
    (fun j => max (c j) 0 + dp / n) (fun j => max (-c j) 0 + dp / n)
    (fun i => add_nonneg (le_max_right _ _)
      (mul_nonneg (by linarith [(abs_le.2 (hr i) : |r i| ≤ 1)]) hq0))
    (fun i => by
      have h1 := mul_le_of_le_one_right (by linarith [(abs_le.2 (hr i) : |r i| ≤ 1)] :
        (0 : ℝ) ≤ 1 - |r i|) hq1
      have := (tc_pn (r i)).2; have := le_max_right (-r i) 0
      linarith)
    (fun i => add_nonneg (le_max_right _ _)
      (mul_nonneg (by linarith [(abs_le.2 (hr i) : |r i| ≤ 1)]) hq0))
    (fun i => by
      have h1 := mul_le_of_le_one_right (by linarith [(abs_le.2 (hr i) : |r i| ≤ 1)] :
        (0 : ℝ) ≤ 1 - |r i|) hq1
      have := (tc_pn (r i)).2; have := le_max_right (r i) 0
      linarith)
    (fun j => add_nonneg (le_max_right _ _) (div_nonneg hdp0 hnR.le))
    (fun j => add_nonneg (le_max_right _ _) (div_nonneg hdp0 hnR.le))
    (fun i => by linarith [(tc_pn (r i)).1])
    (fun j => by linarith [(tc_pn (c j)).1])
    (by rw [sum_add_distrib, sum_add_distrib, ← hP, ← hQ, ht, hdn]; linarith)
    (by
      rw [sum_add_distrib, sum_add_distrib, ← hN, ← hN', ht, hdn]
      rw [hRsum, hCsum] at hsum; linarith)
  refine ⟨A, hA1, hA2, hA3, fun j => (hA4 j).trans ?_⟩
  have hdiff : ∑ i, |r i| - ∑ j', |c j'| = 2 * (P - Q) := by
    rw [hRabs, hCabs]; rw [hRsum, hCsum] at hsum; linarith
  rw [hdiff]
  have key : 2 * (dp / n) ≤ max 0 (2 * (P - Q) / n) := by
    rcases le_total 0 (P - Q) with h | h
    · rw [hdp, max_eq_left h]; exact (le_of_eq (by ring)).trans (le_max_right _ _)
    · rw [hdp, max_eq_right h]; simp
  have := (tc_pn (c j)).2
  linarith
