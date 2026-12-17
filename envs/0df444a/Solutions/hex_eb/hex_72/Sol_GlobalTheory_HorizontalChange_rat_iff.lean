-- Prove2me | solution 1 for GlobalTheory.HorizontalChange.rat_iff
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T06:05:34.185259+00:00
-- url     : https://prove2.me/submissions/66eb1e26-a05e-43f6-9cbf-a7439978fe2e

import Mathlib

noncomputable section
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory MonObj Filter Topology
open scoped ContDiff Real CategoryTheory.Obj ComplexOrder

theorem solution {J : Type} [Fintype J] (x : J → ℝ) :
    (∀ i, ∃ r : ℚ, x i = r) ↔ ∃ N : ℕ, 0 < N ∧ ∀ i, ∃ n : ℤ, (N • x) i = n := by
  classical
  constructor
  · intro h
    choose r hr using h
    refine ⟨∏ i, (r i).den, Finset.prod_pos (fun i _ => (r i).pos), fun i => ?_⟩
    obtain ⟨k, hk⟩ : (r i).den ∣ ∏ j, (r j).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    refine ⟨(r i).num * k, ?_⟩
    simp only [Pi.smul_apply, nsmul_eq_mul, hr i]
    rw [hk, Rat.cast_def]
    have := (r i).pos
    push_cast
    field_simp
  · rintro ⟨N, hN, h⟩ i
    obtain ⟨n, hn⟩ := h i
    refine ⟨n / N, ?_⟩
    simp only [Pi.smul_apply, nsmul_eq_mul] at hn
    have hN' : (N : ℝ) ≠ 0 := by positivity
    push_cast
    rw [eq_div_iff hN']
    linarith
