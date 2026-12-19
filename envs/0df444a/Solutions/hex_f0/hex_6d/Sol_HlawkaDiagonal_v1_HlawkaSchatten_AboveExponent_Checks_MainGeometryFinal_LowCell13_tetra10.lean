-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13.tetra10
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-14T23:43:04.722089+00:00
-- url     : https://prove2.me/submissions/3aa673f8-f6b6-47fd-a1b4-b8e460e01fdb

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
    (hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ))
    (hq1 : 0 ≤ (-36875 / 7683 : ℝ) * a + (-36875 / 7683 : ℝ) * b + (-7325 / 7683 : ℝ) * m + (23282 / 7683 : ℝ))
    (hq2 : 0 ≤ (-10900 / 7683 : ℝ) * a + (-70000 / 7683 : ℝ) * b + (-40450 / 7683 : ℝ) * m + (40450 / 7683 : ℝ))
    (hq3 : 0 ≤ (-1325 / 591 : ℝ) * a + (41875 / 7683 : ℝ) * b + (-1325 / 591 : ℝ) * m + (8951 / 7683 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-28750 / 7683 : ℝ) * a + (-28750 / 7683 : ℝ) * b + (800 / 7683 : ℝ) * m + (15157 / 7683 : ℝ), (-700 / 591 : ℝ) * a + (50000 / 7683 : ℝ) * b + (-700 / 591 : ℝ) * m + (826 / 7683 : ℝ), (625 / 591 : ℝ) * a + (625 / 591 : ℝ) * b + (625 / 591 : ℝ) * m + (-625 / 591 : ℝ), (625 / 591 : ℝ) * a + (625 / 591 : ℝ) * b + (625 / 591 : ℝ) * m + (-625 / 591 : ℝ), (625 / 591 : ℝ) * a + (625 / 591 : ℝ) * b + (625 / 591 : ℝ) * m + (-625 / 591 : ℝ), (-925 / 2561 : ℝ) * a + (-20625 / 2561 : ℝ) * b + (-10775 / 2561 : ℝ) * m + (10775 / 2561 : ℝ), (625 / 591 : ℝ) * a + (625 / 591 : ℝ) * b + (625 / 591 : ℝ) * m + (-625 / 591 : ℝ), (625 / 591 : ℝ) * a + (625 / 591 : ℝ) * b + (625 / 591 : ℝ) * m + (-625 / 591 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
