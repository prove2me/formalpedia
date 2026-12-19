-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13.tetra5
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-14T23:39:52.572087+00:00
-- url     : https://prove2.me/submissions/65459c8c-e73c-43d8-a26d-61c3019cc6a5

import Definitions.hex_81.hex_41.Def_HlawkaDiagonal_v1_MainGeometryFinal_LowCell13_Vertices
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13

attribute [local simp] Matrix.cons_val_two

set_option maxHeartbeats 0 in
theorem solution (a b m : ℝ)
    (hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ))
    (hq1 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ))
    (hq2 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ))
    (hq3 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (145 / 443 : ℝ) * m + (-19066 / 6645 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-10 / 9 : ℝ) * m + (4 / 5 : ℝ), (-10 / 9 : ℝ) * m + (4 / 5 : ℝ), (-25 / 3 : ℝ) * a + (65 / 18 : ℝ) * m + (11 / 15 : ℝ), (-10 / 9 : ℝ) * m + (4 / 5 : ℝ), (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (-3125 / 3987 : ℝ) * m + (-2750 / 1329 : ℝ), (-10 / 9 : ℝ) * m + (4 / 5 : ℝ), (-10 / 9 : ℝ) * m + (4 / 5 : ℝ), (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (21755 / 7974 : ℝ) * m + (-3686 / 2215 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
