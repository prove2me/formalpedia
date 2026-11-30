-- Prove2me | solution 1 for ColomboGeneralK2.Odd.splineOn_zero_sum_eq_indicator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:36:26.64694+00:00
-- url     : https://prove2.me/submissions/7290aa6d-b382-41b3-b761-437107d4a79b

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Theorems.hex_c9.hex_b0.Thm_ColomboGeneralK2_Odd_knotAt_lt
import Theorems.hex_11.hex_bf.Thm_ColomboGeneralK2_Odd_knotAt_ge
import Theorems.hex_b9.hex_1a.Thm_ColomboGeneralK2_Odd_knotAt_mono
import Theorems.hex_c0.hex_ea.Thm_ColomboGeneralK2_Odd_knotAt_shiftVec
import Theorems.hex_18.hex_a6.Thm_ColomboGeneralK2_Odd_splineOn_succ
import Theorems.hex_84.hex_de.Thm_ColomboGeneralK2_Odd_splineOn_zero
import Theorems.hex_70.hex_b6.Thm_ColomboGeneralK2_Odd_indicator_split
import Theorems.hex_5f.hex_bd.Thm_ColomboGeneralK2_Odd_TwoFanData_mergeOpenIndex_val
import Theorems.hex_26.hex_e0.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_mergeOpenIndex
import Theorems.hex_c9.hex_f7.Thm_ColomboGeneralK2_Odd_betaColumns_one
import Theorems.hex_0c.hex_4d.Thm_ColomboGeneralK2_Odd_betaColumns_zero
import Theorems.hex_64.hex_71.Thm_ColomboGeneralK2_Odd_betaConstant_one
import Theorems.hex_cd.hex_44.Thm_ColomboGeneralK2_Odd_betaConstant_two
import Theorems.hex_ea.hex_39.Thm_ColomboGeneralK2_Odd_betaConstant_zero
import Theorems.hex_a9.hex_a0.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_one
import Theorems.hex_38.hex_53.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_three
import Theorems.hex_0c.hex_3c.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_two
import Theorems.hex_e1.hex_26.Thm_ColomboGeneralK2_Odd_groupingSign_one
import Theorems.hex_07.hex_07.Thm_ColomboGeneralK2_Odd_groupingSign_three
import Theorems.hex_76.hex_a2.Thm_ColomboGeneralK2_Odd_groupingSign_two
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
import Theorems.hex_04.hex_16.Thm_ColomboGeneralK2_Odd_pairWedge_betaColumns
import Theorems.hex_7a.hex_30.Thm_ColomboGeneralK2_Odd_truncPow_of_nonpos
import Theorems.hex_f4.hex_3f.Thm_ColomboGeneralK2_Odd_truncPow_of_pos
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.Odd.TwoFanData.mergeOpenIndex_val
attribute [local simp] ColomboGeneralK2.Odd.TwoFanData.openKnot_mergeOpenIndex
attribute [local simp] ColomboGeneralK2.Odd.betaColumns_one
attribute [local simp] ColomboGeneralK2.Odd.betaColumns_zero
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_one
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_two
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_zero
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_one
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_three
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_two
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_one
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_three
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_two
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.Odd.pairWedge_betaColumns
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_nonpos
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_pos
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply


attribute [local simp] ColomboGeneralK2.Odd.knotAt_lt
attribute [local simp] ColomboGeneralK2.Odd.knotAt_ge
attribute [local simp] ColomboGeneralK2.Odd.splineOn_succ
attribute [local simp] ColomboGeneralK2.Odd.splineOn_zero

set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution (n : Nat) {K : Fin (n + 1) → ℝ}
    (hK : Monotone K) (y : ℝ) :
    (∑ i : Fin n, splineOn K i 0 y) =
      if knotAt K 0 ≤ y ∧ y < knotAt K n then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      let K' : Fin (n + 1) → ℝ := shiftVec K
      have hK' : Monotone K' := by
        intro a b hab
        change (shiftVec K) a ≤ (shiftVec K) b
        unfold shiftVec
        exact hK (show (⟨a + 1, Nat.succ_lt_succ a.isLt⟩ : Fin (n + 2)) ≤
          ⟨b + 1, Nat.succ_lt_succ b.isLt⟩ from
          Fin.le_iff_val_le_val.mpr (Nat.succ_le_succ (Fin.le_iff_val_le_val.mp hab)))
      have hstep : (∑ i : Fin (n + 1), splineOn K i 0 y) =
          splineOn K 0 0 y + ∑ i : Fin n, splineOn K (i + 1) 0 y := by
        rw [Fin.sum_univ_succ]
        simp
      have htail : (∑ i : Fin n, splineOn K (i + 1) 0 y) =
          ∑ i : Fin n, splineOn K' i 0 y := by
        apply Finset.sum_congr rfl
        intro i _
        rw [splineOn_zero, splineOn_zero]
        have h1 : knotAt K ((i : Nat) + 1) = knotAt K' (i : Nat) := by
          simpa [K'] using (knotAt_shiftVec K (i : Nat)).symm
        have h2 : knotAt K ((i : Nat) + 1 + 1) = knotAt K' ((i : Nat) + 1) := by
          simpa [K'] using (knotAt_shiftVec K ((i : Nat) + 1)).symm
        rw [h1, h2]
      rw [hstep, htail]
      have hih : (∑ i : Fin n, splineOn K' i 0 y) =
          if knotAt K' 0 ≤ y ∧ y < knotAt K' n then 1 else 0 := ih hK'
      rw [hih]
      rw [splineOn_zero]
      have hk1 : knotAt K' 0 = knotAt K 1 := by
        simpa [K'] using (knotAt_shiftVec K 0)
      have hkn : knotAt K' n = knotAt K (n + 1) := by
        simpa [K'] using (knotAt_shiftVec K n)
      rw [hk1, hkn]
      exact indicator_split ((knotAt_mono hK) (show (0 : Nat) ≤ 1 by omega))
        ((knotAt_mono hK) (show (1 : Nat) ≤ n + 1 by omega))
end ColomboGeneralK2.Odd
