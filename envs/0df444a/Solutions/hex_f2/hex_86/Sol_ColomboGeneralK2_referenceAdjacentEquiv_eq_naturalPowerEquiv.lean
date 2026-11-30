-- Prove2me | solution 1 for ColomboGeneralK2.referenceAdjacentEquiv_eq_naturalPowerEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:28:12.867769+00:00
-- url     : https://prove2.me/submissions/34355335-7ad2-4a38-9010-c005a0e4186d

import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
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
theorem _root_.solution (m : Nat) :
    referenceAdjacentEquiv m = naturalPowerEquiv m := by
  ext x
  rcases x with (i | j)
  · let qs := (pairColumnEquiv m).symm i
    have hi : pairColumnEquiv m qs = i := (pairColumnEquiv m).apply_symm_apply i
    rw [← hi]
    rcases qs with ⟨q, side⟩
    fin_cases side
    · simp [referenceAdjacentEquiv, naturalPairDecode,
        referencePairEquiv, pairColumnEquiv, finProdFinEquiv,
        finCongr_apply]
    · simp [referenceAdjacentEquiv, naturalPairDecode,
        referencePairEquiv, pairColumnEquiv, finProdFinEquiv,
        finCongr_apply]
      omega
  · let qs := (pairColumnEquiv 2).symm j
    have hj : pairColumnEquiv 2 qs = j := (pairColumnEquiv 2).apply_symm_apply j
    rw [← hj]
    rcases qs with ⟨q, side⟩
    fin_cases side
    · simp [referenceAdjacentEquiv, naturalPairDecode,
        referencePairEquiv, pairColumnEquiv, finProdFinEquiv,
        finCongr_apply]
      omega
    · simp [referenceAdjacentEquiv, naturalPairDecode,
        referencePairEquiv, pairColumnEquiv, finProdFinEquiv,
        finCongr_apply]
      omega
end ColomboGeneralK2
