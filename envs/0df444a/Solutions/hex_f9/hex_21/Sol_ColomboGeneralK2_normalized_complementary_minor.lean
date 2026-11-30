-- Prove2me | solution 1 for ColomboGeneralK2.normalized_complementary_minor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:29:18.800491+00:00
-- url     : https://prove2.me/submissions/a1c4ccca-4ec7-4112-968f-815a8ba2d98e

import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Theorems.hex_05.hex_cd.Thm_ColomboGeneralK2_completionMatrix_submatrix_shuffle
import Theorems.hex_73.hex_8b.Thm_ColomboGeneralK2_completionMatrix_mul_normalizedShear
import Theorems.hex_d2.hex_db.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_ne
import Theorems.hex_af.hex_98.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_same
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_ne
attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_same
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply



set_option autoImplicit true
open ColomboGeneralK2
namespace ColomboGeneralK2
theorem _root_.solution
    {R ι κ : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (C : Matrix κ ι R) (e : Equiv.Perm (ι ⊕ κ)) :
    ((normalizedTop C).submatrix id (e ∘ Sum.inl)).det =
      (Equiv.Perm.sign e : R) *
        ((normalizedKernel C).submatrix id (e ∘ Sum.inr)).det := by
  let Hminor := (normalizedTop C).submatrix id (e ∘ Sum.inl)
  let Yminor := (normalizedKernel C).submatrix id (e ∘ Sum.inr)
  let Rfull := completionMatrix C e
  let G := normalizedShear C
  have hshuffle := completionMatrix_submatrix_shuffle C e
  have hmul := completionMatrix_mul_normalizedShear C e
  have hdetG : G.det = 1 := by
    dsimp only [G, normalizedShear]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, one_mul]
  have hdetShuffle : Hminor.det = (Equiv.Perm.sign e : R) * Rfull.det := by
    calc
      Hminor.det =
          (Matrix.fromBlocks Hminor
            ((normalizedTop C).submatrix id (e ∘ Sum.inr)) 0 1).det := by
        rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
      _ = (Rfull.submatrix id e).det := by
        rw [hshuffle]
      _ = (Equiv.Perm.sign e : R) * Rfull.det := Matrix.det_permute' e Rfull
  have hdetMul : Rfull.det = Yminor.det := by
    calc
      Rfull.det = (Rfull * G).det := by
        rw [Matrix.det_mul, hdetG, mul_one]
      _ = (Matrix.fromBlocks 1 0
          (complementSelector e * Matrix.fromRows 1 0) Yminor.transpose).det := by
        rw [hmul]
      _ = Yminor.det := by
        rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul,
          Matrix.det_transpose]
  rw [hdetShuffle, hdetMul]
end ColomboGeneralK2
