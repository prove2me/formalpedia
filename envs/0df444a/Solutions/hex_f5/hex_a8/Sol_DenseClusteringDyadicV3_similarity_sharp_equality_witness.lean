-- Prove2me | solution 1 for DenseClusteringDyadicV3.similarity_sharp_equality_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:51:34.751576+00:00
-- url     : https://prove2.me/submissions/d5454b15-81c5-4413-ac4b-e4795badad93

import Definitions.hex_b2.hex_f4.Def_DenseClusteringDyadicV3_8JPSDE

open DenseClusteringDyadicV3 DenseClusteringDyadicV3.Mat2

theorem solution (r s : Int) :
    let R : Mat2 := ⟨1, -1, 1, 1⟩
    let Rinv : Mat2 := ⟨1, 1, -1, 1⟩
    let Asc : Mat2 := Mat2.mul ⟨s, 0, 0, 1⟩ R
    let Ainv_sc : Mat2 := Mat2.mul Rinv ⟨1, 0, 0, s⟩
    let D : Mat2 := ⟨r, 0, 0, -r⟩
    let S_full := Mat2.mul (Mat2.mul Asc D) Ainv_sc
    let S_cleared : Mat2 := ⟨0, s * s * r, r, 0⟩
    (Mat2.mul Asc Ainv_sc = Mat2.smul (2 * s) Mat2.id) ∧
    (S_full = Mat2.smul 2 S_cleared) ∧
    (Mat2.mul S_cleared S_cleared = Mat2.smul (s * s * r * r) Mat2.id) ∧
    (normSq2 (Mat2.apply S_cleared 0 1) = (s * s * r) * (s * s * r)) := by
  intro R Rinv Asc Ainv_sc D S_full S_cleared
  have hAsc : Asc = ⟨s, -s, 1, 1⟩ := by
    change Mat2.mul ⟨s, 0, 0, 1⟩ ⟨1, -1, 1, 1⟩ = ⟨s, -s, 1, 1⟩
    unfold Mat2.mul; simp
  have hAinv : Ainv_sc = ⟨1, s, -1, s⟩ := by
    change Mat2.mul ⟨1, 1, -1, 1⟩ ⟨1, 0, 0, s⟩ = ⟨1, s, -1, s⟩
    unfold Mat2.mul; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · show Mat2.mul Asc Ainv_sc = Mat2.smul (2 * s) Mat2.id
    rw [hAsc, hAinv]
    unfold Mat2.mul Mat2.smul Mat2.id; simp; grind
  · show Mat2.mul (Mat2.mul Asc D) Ainv_sc = Mat2.smul 2 S_cleared
    rw [hAsc, hAinv]
    have hAD : Mat2.mul ⟨s, -s, 1, 1⟩ ⟨r, 0, 0, -r⟩ = ⟨s * r, s * r, r, -r⟩ := by
      unfold Mat2.mul; simp; grind
    change Mat2.mul (Mat2.mul ⟨s, -s, 1, 1⟩ ⟨r, 0, 0, -r⟩) ⟨1, s, -1, s⟩ = Mat2.smul 2 ⟨0, s * s * r, r, 0⟩
    rw [hAD]
    unfold Mat2.mul Mat2.smul; simp; grind
  · unfold Mat2.mul Mat2.smul Mat2.id; simp; grind
  · unfold normSq2 dot2 Mat2.apply; simp; grind
