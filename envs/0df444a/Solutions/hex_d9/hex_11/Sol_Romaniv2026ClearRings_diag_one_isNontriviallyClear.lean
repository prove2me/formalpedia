-- Prove2me | solution 1 for Romaniv2026ClearRings.diag_one_isNontriviallyClear
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:56:41.527822+00:00
-- url     : https://prove2.me/submissions/67a0afe6-271f-43ff-a01d-d672fe9f5e66

import Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs
import Mathlib
open Romaniv2026ClearRings
open Matrix

theorem solution {R : Type} [CommRing R] [Nontrivial R] (d : R) :
    IsNontriviallyClear (!![1, 0; 0, d] : Matrix (Fin 2) (Fin 2) R) := by
  refine ⟨!![1, -1; -1, 1], !![0, 1; 1, d - 1], ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨!![1, 1; 0, 1], ?_, ?_⟩
    · rw [Matrix.isUnit_iff_isUnit_det]; simp [Matrix.det_fin_two_of]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · intro h
    have := congrFun (congrFun h 0) 0
    simp at this
  · intro h
    rw [Matrix.isUnit_iff_isUnit_det] at h
    simp [Matrix.det_fin_two_of] at h
  · rw [Matrix.isUnit_iff_isUnit_det]; simp [Matrix.det_fin_two_of]
  · ext i j; fin_cases i <;> fin_cases j <;> simp
