-- Prove2me | solution 1 for MindUpload.OrdinalScoring.auditAllNormalizedOrdinalScores
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T21:08:20.748798+00:00
-- url     : https://prove2.me/submissions/e3fdd79f-61e0-4e39-ace4-8a34b6c9539b

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators

theorem os_abel (T s : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range (m+1), (T i - T (i+1)) * s i) =
      T 0 * s 0 + (∑ i ∈ Finset.range m, T (i+1) * (s (i+1) - s i)) - T (m+1) * s m := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

theorem solution
    (n : ℕ) (T : ℕ → ℝ) (lo hi : ℝ) (hend : T (n+1) = 0) :
    (∀ s : ℕ → ℝ, Monotone s → s 0 = 0 → s n = 1 →
      lo ≤ (∑ i ∈ Finset.range (n+1), (T i - T (i+1)) * s i) ∧
      (∑ i ∈ Finset.range (n+1), (T i - T (i+1)) * s i) ≤ hi) ↔
    (∀ j : ℕ, 0 < j → j ≤ n → lo ≤ T j ∧ T j ≤ hi) := by
  constructor
  · intro H j hj hjn
    let s : ℕ → ℝ := fun i => if j ≤ i then 1 else 0
    have hmono : Monotone s := by
      intro x y hxy
      simp only [s]
      split_ifs with h1 h2 <;> first | (exfalso; omega) | exact le_refl _ | norm_num
    have h0 : s 0 = 0 := by simp only [s]; rw [if_neg (by omega)]
    have hn : s n = 1 := by simp only [s]; rw [if_pos hjn]
    have hv : (∑ i ∈ Finset.range (n+1), (T i - T (i+1)) * s i) = T j := by
      rw [os_abel, h0, hend]
      have : (∑ i ∈ Finset.range n, T (i+1) * (s (i+1) - s i)) = T j := by
        rw [Finset.sum_eq_single (j - 1)]
        · have e : j - 1 + 1 = j := by omega
          simp only [s, e]; rw [if_pos (le_refl _), if_neg (by omega)]; ring
        · intro i _ hi
          simp only [s]
          by_cases h1 : j ≤ i
          · rw [if_pos (by omega), if_pos h1]; ring
          · rw [if_neg (by omega), if_neg h1]; ring
        · intro h; simp at h; omega
      rw [this]; ring
    obtain ⟨a, b⟩ := H s hmono h0 hn
    rw [hv] at a b
    exact ⟨a, b⟩
  · intro H s hs h0 hn
    rw [os_abel, h0, hend]
    have hd : ∀ i ∈ Finset.range n, 0 ≤ s (i+1) - s i := by
      intro i _; have := hs (Nat.le_succ i); linarith
    have hsum : (∑ i ∈ Finset.range n, (s (i+1) - s i)) = 1 := by
      rw [Finset.sum_range_sub, hn, h0]; ring
    have hT : ∀ i ∈ Finset.range n, lo ≤ T (i+1) ∧ T (i+1) ≤ hi := by
      intro i hi; simp only [Finset.mem_range] at hi; exact H (i+1) (by omega) (by omega)
    have l1 : (∑ i ∈ Finset.range n, lo * (s (i+1) - s i)) ≤ ∑ i ∈ Finset.range n, T (i+1) * (s (i+1) - s i) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hT i hi).1 (hd i hi)
    have l2 : (∑ i ∈ Finset.range n, T (i+1) * (s (i+1) - s i)) ≤ ∑ i ∈ Finset.range n, hi * (s (i+1) - s i) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hT i hi).2 (hd i hi)
    rw [← Finset.mul_sum, hsum] at l1 l2
    constructor <;> linarith
