-- Prove2me | solution 1 for LefebvreLemmas.geo_empirical_cantelli
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:50:02.80671+00:00
-- url     : https://prove2.me/submissions/6c418c6a-83a2-4174-9819-750f5d328d4e

import Mathlib

set_option autoImplicit false

universe u

theorem solution {ι : Type u} [Fintype ι] [Nonempty ι] (x : ι → ℝ) (μ V t : ℝ)
    (hμ : μ = (∑ i, x i) / Fintype.card ι) (hV : V = ∑ i, (x i - μ) ^ 2) (ht : 0 < t) :
    ((Finset.univ.filter (fun i => μ + t ≤ x i)).card : ℝ) * (V + Fintype.card ι * t ^ 2) ≤
      Fintype.card ι * V := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  set A : ℝ := ((Finset.univ.filter (fun i => μ + t ≤ x i)).card : ℝ) with hAdef
  have hn0 : 0 < n := by simp [hn, Fintype.card_pos]
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  have hc : ∑ i, (x i - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hμ, ← hn]
    field_simp
    ring
  set u := V / (n * t) with hu
  have hu0 : 0 ≤ u := by positivity
  have htu : n * t * u = V := by rw [hu]; field_simp
  have hsum : ∑ i, (x i - μ + u) ^ 2 = V + n * u ^ 2 := by
    have e : ∀ i, (x i - μ + u) ^ 2 = (x i - μ) ^ 2 + 2 * u * (x i - μ) + u ^ 2 := fun i => by ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hc, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← hn, hV]
    ring
  have hA : A * (t + u) ^ 2 ≤ V + n * u ^ 2 := by
    rw [← hsum, hAdef]
    calc ((Finset.univ.filter (fun i => μ + t ≤ x i)).card : ℝ) * (t + u) ^ 2
        = ∑ i ∈ Finset.univ.filter (fun i => μ + t ≤ x i), (t + u) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i => μ + t ≤ x i), (x i - μ + u) ^ 2 := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          have h := (Finset.mem_filter.1 hi).2
          nlinarith
      _ ≤ ∑ i, (x i - μ + u) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => sq_nonneg _)
  have h2 := mul_le_mul_of_nonneg_right hA (sq_nonneg (n * t))
  have hW : 0 < V + n * t ^ 2 := by positivity
  have h3 : A * (V + n * t ^ 2) * (V + n * t ^ 2) ≤ n * V * (V + n * t ^ 2) := by
    have eL : A * (t + u) ^ 2 * (n * t) ^ 2 = A * (V + n * t ^ 2) * (V + n * t ^ 2) := by
      linear_combination (A * (n * t * u + V + 2 * n * t ^ 2)) * htu
    have eR : (V + n * u ^ 2) * (n * t) ^ 2 = n * V * (V + n * t ^ 2) := by
      linear_combination (n * (n * t * u + V)) * htu
    rw [← eL, ← eR]
    exact h2
  exact le_of_mul_le_mul_right h3 hW
