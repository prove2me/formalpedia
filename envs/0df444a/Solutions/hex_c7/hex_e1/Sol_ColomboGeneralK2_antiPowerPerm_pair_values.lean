-- Prove2me | solution 1 for ColomboGeneralK2.antiPowerPerm_pair_values
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:27:01.927741+00:00
-- url     : https://prove2.me/submissions/f7220cbe-5064-46c3-bdda-e23341f9306a

import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Theorems.hex_f4.hex_09.Thm_ColomboGeneralK2_finRotate_symm_zero_eq_last
import Theorems.hex_66.hex_13.Thm_ColomboGeneralK2_finRotate_symm_succ_eq_castSucc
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
theorem _root_.solution (s : Nat) :
    (∀ q : Fin s, ((antiPowerPerm s (pairCol s q 0) : Fin (2 * s)) : Nat) = q) ∧
    (∀ q : Fin s, ((antiPowerPerm s (pairCol s q 1) : Fin (2 * s)) : Nat) =
      2 * s - 1 - q) := by
  induction s with
  | zero =>
      constructor <;> intro q <;> exact Fin.elim0 q
  | succ s ih =>
      constructor
      · intro q
        refine Fin.cases ?_ (fun q ↦ ?_) q
        · simp [antiPowerPerm]
        · rw [pairCol_succ_succ_left, antiPowerPerm, extendZero_succ,
            Equiv.trans_apply, pairCol_right_castSucc_eq_left_succ,
            finRotate_symm_succ_eq_castSucc, extendLast_castSucc]
          simpa using congrArg Nat.succ (ih.1 q)
      · intro q
        refine Fin.cases ?_ (fun q ↦ ?_) q
        · rw [pairCol_succ_zero_right, antiPowerPerm, extendZero_succ,
            Equiv.trans_apply, finRotate_symm_zero_eq_last, extendLast_last]
          simp
          omega
        · rw [pairCol_succ_succ_right, antiPowerPerm, extendZero_succ,
            Equiv.trans_apply, finRotate_symm_succ_eq_castSucc,
            extendLast_castSucc]
          simp only [Fin.val_succ, Fin.val_castSucc]
          rw [ih.2 q]
          omega
end ColomboGeneralK2
