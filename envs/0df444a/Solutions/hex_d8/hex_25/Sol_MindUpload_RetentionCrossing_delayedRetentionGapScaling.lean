-- Prove2me | solution 1 for MindUpload.RetentionCrossing.delayedRetentionGapScaling
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T21:55:11.799347+00:00
-- url     : https://prove2.me/submissions/4c39f027-524a-4df7-8f19-c31a93467495

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Ring

open scoped BigOperators

theorem solution
    {I J : Type*} [Fintype I] [Fintype J]
    (a r : I → ℝ) (b q : J → ℝ) (ρ : ℝ) (t k : ℕ)
    (hρ : 0 < ρ) (_hρmax : ρ ≤ 1)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hr : ∀ i, ρ ≤ r i) (_hrmax : ∀ i, r i ≤ 1)
    (hq0 : ∀ j, 0 ≤ q j) (hq : ∀ j, q j ≤ ρ) :
    ρ^k * ((∑ i, a i * (r i)^t) - (∑ j, b j * (q j)^t)) ≤
      (∑ i, a i * (r i)^(t+k)) - (∑ j, b j * (q j)^(t+k)) := by
  have ha_term : ∀ i, ρ^k * (a i * (r i)^t) ≤ a i * (r i)^(t+k) := by
    intro i
    have h1 : ρ^k ≤ (r i)^k := pow_le_pow_left₀ hρ.le (hr i) k
    have hri : 0 ≤ r i := le_trans hρ.le (hr i)
    have h2 : 0 ≤ a i * (r i)^t := mul_nonneg (ha i) (pow_nonneg hri t)
    have h3 : ρ^k * (a i * (r i)^t) ≤ (r i)^k * (a i * (r i)^t) :=
      mul_le_mul_of_nonneg_right h1 h2
    have h4 : (r i)^k * (a i * (r i)^t) = a i * (r i)^(t+k) := by
      rw [pow_add]; ring
    exact le_trans h3 (le_of_eq h4)
  have hb_term : ∀ j, b j * (q j)^(t+k) ≤ ρ^k * (b j * (q j)^t) := by
    intro j
    have h1 : (q j)^k ≤ ρ^k := pow_le_pow_left₀ (hq0 j) (hq j) k
    have h2 : 0 ≤ b j * (q j)^t := mul_nonneg (hb j) (pow_nonneg (hq0 j) t)
    have h3 : (q j)^k * (b j * (q j)^t) ≤ ρ^k * (b j * (q j)^t) :=
      mul_le_mul_of_nonneg_right h1 h2
    have h4 : (q j)^k * (b j * (q j)^t) = b j * (q j)^(t+k) := by
      rw [pow_add]; ring
    exact le_trans (le_of_eq h4.symm) h3
  have hA : ρ^k * (∑ i, a i * (r i)^t) ≤ ∑ i, a i * (r i)^(t+k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => ha_term i
  have hB : (∑ j, b j * (q j)^(t+k)) ≤ ρ^k * (∑ j, b j * (q j)^t) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hb_term j
  rw [mul_sub]
  exact sub_le_sub hA hB
