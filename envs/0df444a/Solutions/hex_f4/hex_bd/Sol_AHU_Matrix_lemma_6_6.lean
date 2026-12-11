-- Prove2me | solution 1 for AHU.Matrix.lemma_6_6
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T00:02:52.77502+00:00
-- url     : https://prove2.me/submissions/6d5504b0-0a5a-49b9-8d2b-a18367fb9e43

import Mathlib
import Definitions.hex_fd.hex_35.Def_AHU_Matrix_IsUpperTriangular
import Definitions.hex_49.hex_ee.Def_AHU_Matrix_schurComplement

set_option autoImplicit false

open AHU.Matrix

theorem solution {K : Type*} [Field K] {k l : ℕ}
    (A : _root_.Matrix (Fin (k + l)) (Fin (k + l)) K) (hA : A.det ≠ 0) :
    (AHU.Matrix.IsUpperTriangular A →
      (IsUnit (AHU.Matrix.blk11 A) ∧ (AHU.Matrix.blk11 A).det ≠ 0 ∧ AHU.Matrix.IsUpperTriangular (AHU.Matrix.blk11 A)) ∧
      (IsUnit (AHU.Matrix.schurComplement A) ∧ (AHU.Matrix.schurComplement A).det ≠ 0 ∧
        AHU.Matrix.IsUpperTriangular (AHU.Matrix.schurComplement A))) ∧
    (AHU.Matrix.IsLowerTriangular A →
      (IsUnit (AHU.Matrix.blk11 A) ∧ (AHU.Matrix.blk11 A).det ≠ 0 ∧ AHU.Matrix.IsLowerTriangular (AHU.Matrix.blk11 A)) ∧
      (IsUnit (AHU.Matrix.schurComplement A) ∧ (AHU.Matrix.schurComplement A).det ≠ 0 ∧
        AHU.Matrix.IsLowerTriangular (AHU.Matrix.schurComplement A))) := by
  constructor
  · -- Upper triangular case
    intro hU
    have hdetU : A.det = ∏ i : Fin (k + l), A i i := by
      apply Matrix.det_of_isUpperTriangular
      intro i j hij
      exact hU i j hij
    have hdiag : ∀ i : Fin (k + l), A i i ≠ 0 := by
      have h := hA
      rw [hdetU, Finset.prod_ne_zero_iff] at h
      exact fun i => h i (Finset.mem_univ i)
    -- blk21 = 0 entrywise
    have hblk21 : blk21 A = 0 := by
      ext i j
      have e : blk21 A i j = A (Fin.natAdd k i) (Fin.castAdd l j) := rfl
      rw [e]
      apply hU
      simp only [Fin.val_natAdd, Fin.val_castAdd]
      have hj : (j : ℕ) < k := j.isLt
      omega
    have hS : schurComplement A = blk22 A := by
      simp [schurComplement, hblk21]
    have htri11 : IsUpperTriangular (blk11 A) := by
      intro i j hij
      have e : blk11 A i j = A (Fin.castAdd l i) (Fin.castAdd l j) := rfl
      rw [e]
      apply hU
      simpa only [Fin.val_castAdd] using hij
    have htri22 : IsUpperTriangular (blk22 A) := by
      intro i j hij
      have e : blk22 A i j = A (Fin.natAdd k i) (Fin.natAdd k j) := rfl
      rw [e]
      apply hU
      simp only [Fin.val_natAdd]
      omega
    have hdet11 : (blk11 A).det ≠ 0 := by
      have hd : (blk11 A).det = ∏ i : Fin k, blk11 A i i := by
        apply Matrix.det_of_isUpperTriangular
        intro i j hij
        exact htri11 i j hij
      rw [hd, Finset.prod_ne_zero_iff]
      intro i _
      have e : blk11 A i i = A (Fin.castAdd l i) (Fin.castAdd l i) := rfl
      rw [e]
      exact hdiag _
    have hdet22 : (blk22 A).det ≠ 0 := by
      have hd : (blk22 A).det = ∏ i : Fin l, blk22 A i i := by
        apply Matrix.det_of_isUpperTriangular
        intro i j hij
        exact htri22 i j hij
      rw [hd, Finset.prod_ne_zero_iff]
      intro i _
      have e : blk22 A i i = A (Fin.natAdd k i) (Fin.natAdd k i) := rfl
      rw [e]
      exact hdiag _
    refine ⟨⟨?_, hdet11, htri11⟩, ?_⟩
    · exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet11)
    · rw [hS]
      exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet22),
        hdet22, htri22⟩
  · -- Lower triangular case
    intro hL
    have hdetL : A.det = ∏ i : Fin (k + l), A i i := by
      apply Matrix.det_of_isLowerTriangular
      intro i j hij
      exact hL i j hij
    have hdiag : ∀ i : Fin (k + l), A i i ≠ 0 := by
      have h := hA
      rw [hdetL, Finset.prod_ne_zero_iff] at h
      exact fun i => h i (Finset.mem_univ i)
    have hblk12 : blk12 A = 0 := by
      ext i j
      have e : blk12 A i j = A (Fin.castAdd l i) (Fin.natAdd k j) := rfl
      rw [e]
      apply hL
      simp only [Fin.val_natAdd, Fin.val_castAdd]
      have hi : (i : ℕ) < k := i.isLt
      omega
    have hS : schurComplement A = blk22 A := by
      simp [schurComplement, hblk12]
    have htri11 : IsLowerTriangular (blk11 A) := by
      intro i j hij
      have e : blk11 A i j = A (Fin.castAdd l i) (Fin.castAdd l j) := rfl
      rw [e]
      apply hL
      simpa only [Fin.val_castAdd] using hij
    have htri22 : IsLowerTriangular (blk22 A) := by
      intro i j hij
      have e : blk22 A i j = A (Fin.natAdd k i) (Fin.natAdd k j) := rfl
      rw [e]
      apply hL
      simp only [Fin.val_natAdd]
      omega
    have hdet11 : (blk11 A).det ≠ 0 := by
      have hd : (blk11 A).det = ∏ i : Fin k, blk11 A i i := by
        apply Matrix.det_of_isLowerTriangular
        intro i j hij
        exact htri11 i j hij
      rw [hd, Finset.prod_ne_zero_iff]
      intro i _
      have e : blk11 A i i = A (Fin.castAdd l i) (Fin.castAdd l i) := rfl
      rw [e]
      exact hdiag _
    have hdet22 : (blk22 A).det ≠ 0 := by
      have hd : (blk22 A).det = ∏ i : Fin l, blk22 A i i := by
        apply Matrix.det_of_isLowerTriangular
        intro i j hij
        exact htri22 i j hij
      rw [hd, Finset.prod_ne_zero_iff]
      intro i _
      have e : blk22 A i i = A (Fin.natAdd k i) (Fin.natAdd k i) := rfl
      rw [e]
      exact hdiag _
    refine ⟨⟨?_, hdet11, htri11⟩, ?_⟩
    · exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet11)
    · rw [hS]
      exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet22),
        hdet22, htri22⟩

