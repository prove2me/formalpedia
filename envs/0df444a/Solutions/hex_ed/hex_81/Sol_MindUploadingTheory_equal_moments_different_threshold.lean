-- Prove2me | solution 1 for MindUploadingTheory.equal_moments_different_threshold
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:34:52.175991+00:00
-- url     : https://prove2.me/submissions/b43921e7-c79c-46d0-b91e-bd7122ef2709

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

theorem solution :
    let x : Fin 4 → ℝ := fun i => if i.val < 2 then -1 else 1
    let y : Fin 4 → ℝ := fun i => if i = 0 then -Real.sqrt 2
      else if i = 3 then Real.sqrt 2 else 0
    (∑ i, x i)/4 = 0 ∧ (∑ i, y i)/4 = 0 ∧
    (∑ i, (x i)^2)/4 = 1 ∧ (∑ i, (y i)^2)/4 = 1 ∧
    (∑ i, if 1 < x i then (1:ℝ) else 0)/4 = 0 ∧
    (∑ i, if 1 < y i then (1:ℝ) else 0)/4 = 1/4 := by
  have hneg : ¬ (1 : ℝ) < -Real.sqrt 2 :=
    not_lt.mpr ((neg_nonpos.mpr (Real.sqrt_nonneg _)).trans zero_le_one)
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [Fin.sum_univ_four]
  norm_num [Real.one_lt_sqrt_two, hneg, neg_sq, hsq,
    show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 0 by decide,
    show (2 : Fin 4) ≠ 3 by decide, show (3 : Fin 4) ≠ 0 by decide]
