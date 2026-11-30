-- Prove2me | solution 1 for Auto.dot_le_of_prefix_sums
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:40:56.754227+00:00
-- url     : https://prove2.me/submissions/dc19d266-c9e6-4521-8970-fc069159c206

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Finset Real
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(n : ℕ) (c x b : ℕ → ℝ)
    (hc : ∀ i, i < n - 1 → c (i + 1) ≤ c i)
    (hsum : ∑ i ∈ Finset.range n, x i = ∑ i ∈ Finset.range n, b i)
    (hpref : ∀ k, k ≤ n →
      ∑ i ∈ Finset.range k, x i ≤ ∑ i ∈ Finset.range k, b i) :
    ∑ i ∈ Finset.range n, c i * x i ≤ ∑ i ∈ Finset.range n, c i * b i := by
  have hbp := Finset.sum_range_by_parts c (fun i => b i - x i) n
  simp only [smul_eq_mul] at hbp
  have hD : ∀ k ≤ n, 0 ≤ ∑ i ∈ Finset.range k, (b i - x i) := by
    intro k hk
    rw [Finset.sum_sub_distrib]; linarith [hpref k hk]
  have hDn : ∑ i ∈ Finset.range n, (b i - x i) = 0 := by
    rw [Finset.sum_sub_distrib]; linarith
  have hnonneg : 0 ≤ ∑ i ∈ Finset.range n, c i * (b i - x i) := by
    rw [hbp, hDn, mul_zero, zero_sub, ← Finset.sum_neg_distrib]
    apply Finset.sum_nonneg
    intro i hi
    rw [Finset.mem_range] at hi
    have h1 := hc i hi
    have h2 := hD (i + 1) (by omega)
    nlinarith
  have : ∑ i ∈ Finset.range n, c i * (b i - x i) =
      ∑ i ∈ Finset.range n, c i * b i - ∑ i ∈ Finset.range n, c i * x i := by
    rw [← Finset.sum_sub_distrib]; congr 1; funext i; ring
  linarith
