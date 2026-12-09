-- Prove2me | solution 1 for Hsu2026.ex1_lambda1_infinite
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T08:37:18.762365+00:00
-- url     : https://prove2.me/submissions/664024f4-6cf4-4e8e-abc8-6f3c349a7c20

import Definitions.hex_66.hex_de.Def_Hsu2026_Defs
import Mathlib
open Hsu2026

theorem solution (M : ℝ) :
    ∃ μ ν : Fin 3 → ℝ, IsProbRow μ ∧ IsProbRow ν ∧ μ ≠ ν ∧
      M * l1norm (μ - ν) < rowDist (ex1Chain μ) (ex1Chain ν) := by
  set s : ℝ := 1 / (2 * |M| + 2) with hs
  have hM : 0 ≤ |M| := abs_nonneg M
  have hden : 0 < 2 * |M| + 2 := by linarith
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 / 2 := by
    rw [hs]; rw [div_le_div_iff₀ hden (by norm_num)]; linarith
  have hMs : 2 * M * s < 1 := by
    have h1 : 2 * |M| * s < 1 := by
      rw [hs, mul_one_div, div_lt_one hden]; linarith
    have : M ≤ |M| := le_abs_self M
    nlinarith
  have hsq : Real.sqrt (s ^ 2) = s := Real.sqrt_sq hs0.le
  refine ⟨![1 - s ^ 2, 0, s ^ 2], ![1, 0, 0], ⟨fun i => ?_, ?_⟩, ⟨fun i => ?_, ?_⟩, ?_, ?_⟩
  · fin_cases i <;> simp <;> (try rw [abs_of_pos hs0]) <;> nlinarith
  · simp [Fin.sum_univ_three]
  · fin_cases i <;> simp
  · simp [Fin.sum_univ_three]
  · intro h
    have := congrFun h 2
    simp at this
    exact hs0.ne' this
  · have hl1 : l1norm (![1 - s ^ 2, 0, s ^ 2] - ![1, 0, 0]) = 2 * s ^ 2 := by
      simp [l1norm, Fin.sum_univ_three, abs_of_pos (pow_pos hs0 2)]
      ring
    have hrow : l1norm (ex1Chain ![1 - s ^ 2, 0, s ^ 2] 0 - ex1Chain ![1, 0, 0] 0) = s := by
      simp only [l1norm, ex1Chain, ex1Mat, Fin.sum_univ_three, Pi.sub_apply]
      simp [hsq]
      have e1 : (1 + s) / 4 - 4⁻¹ = s / 4 := by ring
      have e2 : (1 - s) / 2 - 2⁻¹ = -(s / 2) := by ring
      rw [e1, e2, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
      ring
    have hle : l1norm (ex1Chain ![1 - s ^ 2, 0, s ^ 2] 0 - ex1Chain ![1, 0, 0] 0) ≤
        rowDist (ex1Chain ![1 - s ^ 2, 0, s ^ 2]) (ex1Chain ![1, 0, 0]) :=
      le_ciSup (f := fun i => l1norm (ex1Chain ![1 - s ^ 2, 0, s ^ 2] i - ex1Chain ![1, 0, 0] i))
        (Set.finite_range _).bddAbove 0
    rw [hl1]
    rw [hrow] at hle
    nlinarith
