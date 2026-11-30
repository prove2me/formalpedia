-- Prove2me | solution 1 for ColomboGeneralK2.Odd.subdiag_zero_lower_order_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:32:02.269058+00:00
-- url     : https://prove2.me/submissions/cf9ebf0e-57a0-4a4f-84ac-40ed30c02d1b

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Theorems.hex_ca.hex_d9.Thm_ColomboGeneralK2_Odd_prefixOrderEmb_apply
import Theorems.hex_9c.hex_12.Thm_ColomboGeneralK2_Odd_suffixOrderEmb_apply
import Theorems.hex_5d.hex_06.Thm_ColomboGeneralK2_Odd_matrixMinor_pos_of_supported_subdiag_zero_of_lower_order
import Theorems.hex_42.hex_05.Thm_ColomboGeneralK2_OddPlucker_frontPerm_succ
import Theorems.hex_74.hex_ea.Thm_ColomboGeneralK2_OddPlucker_frontPerm_zero
import Theorems.hex_3a.hex_6e.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_addTwo
import Theorems.hex_c9.hex_be.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_one
import Theorems.hex_18.hex_ae.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_zero
import Theorems.hex_78.hex_16.Thm_ColomboGeneralK2_OddPlucker_qRow_addTwo
import Theorems.hex_bb.hex_b7.Thm_ColomboGeneralK2_OddPlucker_qRow_one
import Theorems.hex_89.hex_57.Thm_ColomboGeneralK2_OddPlucker_qRow_zero
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_succ
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_zero


attribute [local simp] ColomboGeneralK2.Odd.prefixOrderEmb_apply
attribute [local simp] ColomboGeneralK2.Odd.suffixOrderEmb_apply

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution
    {r c n : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A)
    (rows : Fin (n + 2) ↪o Fin r) (cols : Fin (n + 2) ↪o Fin c)
    (hsupp : DiagonalSupported S rows cols)
    (t : Fin (n + 1))
    (hzero : A (rows t.succ) (cols t.castSucc) = 0)
    (hLower : ∀ l : Nat, l < n + 2 →
      ∀ (subRows : Fin l ↪o Fin r) (subCols : Fin l ↪o Fin c),
        DiagonalSupported S subRows subCols →
          0 < matrixMinor A subRows subCols) :
    0 < matrixMinor A rows cols := by
  let a : Nat := t
  let b : Nat := n - t
  have hsize : (a + 1) + (b + 1) = n + 2 := by
    dsimp [a, b]
    omega
  let cast : Fin ((a + 1) + (b + 1)) ≃o Fin (n + 2) :=
    Fin.castOrderIso hsize
  let rows' : Fin ((a + 1) + (b + 1)) ↪o Fin r :=
    cast.toOrderEmbedding.comp rows
  let cols' : Fin ((a + 1) + (b + 1)) ↪o Fin c :=
    cast.toOrderEmbedding.comp cols
  have hsupp' : DiagonalSupported S rows' cols' :=
    hsupp.comp cast.toOrderEmbedding
  have hleft : cast (Fin.castAdd (b + 1) (Fin.last a)) = t.castSucc := by
    apply Fin.ext
    simp [cast, a, b]
  have hright : cast (Fin.natAdd (a + 1) (0 : Fin (b + 1))) = t.succ := by
    apply Fin.ext
    simp [cast, a, b]
  have hcross : A
      (rows' (Fin.natAdd (a + 1) (0 : Fin (b + 1))))
      (cols' (Fin.castAdd (b + 1) (Fin.last a))) = 0 := by
    simpa [rows', cols', hleft, hright] using hzero
  have hpos : 0 < matrixMinor A rows' cols' := by
    apply matrixMinor_pos_of_supported_subdiag_zero_of_lower_order
      S rows' cols' hsupp' hcross
    intro l hl subRows subCols hsub
    apply hLower l
    · simpa [hsize] using hl
    · exact hsub
  rw [matrixMinor] at hpos ⊢
  have hdet := Matrix.det_submatrix_equiv_self cast.toEquiv
    (A.submatrix rows cols)
  rw [← hdet]
  simpa [rows', cols', Matrix.submatrix_submatrix] using hpos
end ColomboGeneralK2.Odd
