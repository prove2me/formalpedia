-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_3_3_fixed_point_chain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:53:18.655776+00:00
-- url     : https://prove2.me/submissions/94a4a765-9b87-456c-b52d-ae209668a97f

import Mathlib

theorem solution {P J : Type} [Fintype P] [Fintype J] (F : Set (P → ℝ))
    (τx : P → ℝ) (gx gy : J → P → ℝ) (x y : P → ℝ) (lam α β : J → ℝ) (D : ℝ)
    (hy : y ∈ F) (hlam : ∀ j, 0 ≤ lam j)
    (hmin : ∀ z ∈ F, ∑ p, (τx p + ∑ j, lam j * gx j p) * x p ≤
      ∑ p, (τx p + ∑ j, lam j * gx j p) * z p)
    (hsmooth : ∀ j, ∑ p, gx j p * y p ≤ α j * ∑ p, gy j p * y p + β j * ∑ p, gx j p * x p)
    (hD : ∑ p, τx p * (y p - x p) ≤ D) :
    ∑ p, τx p * (y p - x p) ≥ ∑ j, lam j * ∑ p, gx j p * (x p - y p) ∧
    (∀ j, ∑ p, gx j p * (x p - y p) = ∑ p, gx j p * x p - ∑ p, gx j p * y p ∧
      ∑ p, gx j p * (x p - y p) ≥ (1 - β j) * ∑ p, gx j p * x p - α j * ∑ p, gy j p * y p) ∧
    D ≥ ∑ p, τx p * (y p - x p) ∧
    ∑ p, τx p * (y p - x p) ≥
      ∑ j, lam j * ((1 - β j) * ∑ p, gx j p * x p - α j * ∑ p, gy j p * y p) := by
  have h1 : ∑ j, lam j * ∑ p, gx j p * (x p - y p) =
      ∑ p, (∑ j, lam j * gx j p) * (x p - y p) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 := hmin y hy
  have h3 : ∑ p, (τx p + ∑ j, lam j * gx j p) * y p - ∑ p, (τx p + ∑ j, lam j * gx j p) * x p =
      ∑ p, τx p * (y p - x p) - ∑ p, (∑ j, lam j * gx j p) * (x p - y p) := by
    simp only [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have part1 : ∑ p, τx p * (y p - x p) ≥ ∑ j, lam j * ∑ p, gx j p * (x p - y p) := by
    rw [h1]; linarith
  have part2 : ∀ j, ∑ p, gx j p * (x p - y p) = ∑ p, gx j p * x p - ∑ p, gx j p * y p ∧
      ∑ p, gx j p * (x p - y p) ≥ (1 - β j) * ∑ p, gx j p * x p - α j * ∑ p, gy j p * y p := by
    intro j
    have e : ∑ p, gx j p * (x p - y p) = ∑ p, gx j p * x p - ∑ p, gx j p * y p := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    refine ⟨e, ?_⟩
    have := hsmooth j
    rw [e]; linarith
  refine ⟨part1, part2, hD, le_trans ?_ part1⟩
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (part2 j).2 (hlam j)
