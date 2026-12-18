-- Prove2me | solution 1 for InvariantMeasures.symplectic_preserves_liouville
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-18T02:13:43.008885+00:00
-- url     : https://prove2.me/submissions/c70a6ea8-e199-474f-9c67-f3c359d548b9

import Mathlib
import Definitions.hex_68.hex_54.Def_InvariantMeasures_Defs
open InvariantMeasures MeasureTheory

theorem solution (n : ℕ) (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hS : IsSymplectic n S) :
    MeasurePreserving (Matrix.toLin' S) volume volume := by
  have hJ : (symplecticForm n).det ≠ 0 := by
    have h : symplecticForm n * symplecticForm n = -1 := by
      ext i j
      rcases i with a | a <;> rcases j with b | b <;>
        simp [symplecticForm, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type] <;> split_ifs <;> simp
    have h2 := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_neg] at h2
    intro h0
    rw [h0] at h2
    simp at h2
  have hdet : S.det ^ 2 = 1 := by
    have h := congrArg Matrix.det hS
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
    have : (symplecticForm n).det * (S.det * S.det - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hJ
    · linear_combination h1
  have habs : |S.det| = 1 := by
    have : |S.det| ^ 2 = 1 := by rw [sq_abs]; exact hdet
    nlinarith [abs_nonneg S.det]
  refine ⟨(Matrix.toLin' S).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar volume
    (by rw [LinearMap.det_toLin']; intro h; rw [h] at habs; simp at habs)]
  rw [LinearMap.det_toLin', abs_inv, habs]
  simp
