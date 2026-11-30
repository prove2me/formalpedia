-- Prove2me | solution 1 for ColomboGeneralK2.Odd.boehm_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:39:11.14213+00:00
-- url     : https://prove2.me/submissions/bb543aad-951e-4b53-ac67-601d8b70764f

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
import Theorems.hex_9b.hex_e1.Thm_ColomboGeneralK2_Odd_insertPos_ge_of_le
import Theorems.hex_d1.hex_59.Thm_ColomboGeneralK2_Odd_insertPos_lt_of_lt
import Theorems.hex_7f.hex_aa.Thm_ColomboGeneralK2_Odd_knotAt_insertKnot_lt
import Theorems.hex_a8.hex_4e.Thm_ColomboGeneralK2_Odd_knotAt_insertKnot_eq
import Theorems.hex_63.hex_64.Thm_ColomboGeneralK2_Odd_knotAt_insertKnot_gt
import Theorems.hex_9a.hex_6d.Thm_ColomboGeneralK2_Odd_indicator_insert_split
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
import Theorems.hex_11.hex_bf.Thm_ColomboGeneralK2_Odd_knotAt_ge
import Theorems.hex_c9.hex_b0.Thm_ColomboGeneralK2_Odd_knotAt_lt
import Theorems.hex_04.hex_16.Thm_ColomboGeneralK2_Odd_pairWedge_betaColumns
import Theorems.hex_18.hex_a6.Thm_ColomboGeneralK2_Odd_splineOn_succ
import Theorems.hex_84.hex_de.Thm_ColomboGeneralK2_Odd_splineOn_zero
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
attribute [local simp] ColomboGeneralK2.Odd.knotAt_ge
attribute [local simp] ColomboGeneralK2.Odd.knotAt_lt
attribute [local simp] ColomboGeneralK2.Odd.pairWedge_betaColumns
attribute [local simp] ColomboGeneralK2.Odd.splineOn_succ
attribute [local simp] ColomboGeneralK2.Odd.splineOn_zero
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_nonpos
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_pos
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply



set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (τ : ℝ) (i : Nat) (x : ℝ) (hbound : i + 2 ≤ n) :
    splineOn K i 0 x = aCoeff K τ i 0 * splineOn (insertKnot K τ) i 0 x
      + bCoeff K τ i 0 * splineOn (insertKnot K τ) (i + 1) 0 x := by
  by_cases hle : i + 1 ≤ insertPos K τ
  · by_cases hsplit : i + 1 = insertPos K τ
    · -- split region: i + 1 = p
      have hin : i < n := by omega
      have hipn : i + 1 < n := by omega
      have hilt : i < insertPos K τ := by
        rw [← hsplit]
        exact Nat.lt_succ_self i
      have hKpre : knotAt K i < τ := by
        rw [knotAt_lt K i hin]
        exact insertPos_lt_of_lt hK τ (i := ⟨i, hin⟩) hilt
      have hKp : τ ≤ knotAt K (i + 1) := by
        rw [knotAt_lt K (i + 1) hipn]
        exact insertPos_ge_of_le hK τ (i := ⟨i + 1, hipn⟩) (le_of_eq hsplit.symm)
      have hKi1 : knotAt (insertKnot K τ) (i + 1) = τ := by
        rw [hsplit, knotAt_insertKnot_eq]
      have hKi2 : knotAt (insertKnot K τ) (i + 2) = knotAt K (i + 1) := by
        have hpg : insertPos K τ < i + 2 := by rw [← hsplit]; omega
        simpa using (knotAt_insertKnot_gt K τ hpg hbound)
      have ha : aCoeff K τ i 0 = 1 := by
        have h1 : ¬ i + 1 < insertPos K τ := by omega
        have h2 : ¬ insertPos K τ ≤ i := by omega
        simp [aCoeff, h1, h2]
        rw [hKi1]
        have hden : τ - knotAt K i ≠ 0 := sub_ne_zero.mpr (ne_of_gt hKpre)
        simp [hden]
      have hb : bCoeff K τ i 0 = if knotAt K (i + 1) = τ then 0 else 1 := by
        have h1 : ¬ i + 1 < insertPos K τ := by omega
        have h2 : ¬ insertPos K τ ≤ i := by omega
        simp [bCoeff, h1, h2]
        rw [hKi2, hKi1]
        by_cases heq : knotAt K (i + 1) = τ
        · simp [heq]
        · have hden : knotAt K (i + 1) - τ ≠ 0 := sub_ne_zero.mpr heq
          simp [heq, hden]
      rw [ha, hb]
      rw [splineOn_zero, splineOn_zero, splineOn_zero]
      have hKi : knotAt (insertKnot K τ) i = knotAt K i := by
        exact knotAt_insertKnot_lt K τ (by omega)
      rw [hKi, hKi1, hKi2]
      exact indicator_insert_split (knotAt K i) (knotAt K (i + 1)) τ x hKpre hKp
    · -- identity region: i + 1 < p
      have hlt : i + 1 < insertPos K τ := lt_of_le_of_ne hle hsplit
      have ha : aCoeff K τ i 0 = 1 := by simp [aCoeff, hlt]
      have hb : bCoeff K τ i 0 = 0 := by simp [bCoeff, hlt]
      rw [ha, hb, one_mul, zero_mul, add_zero]
      rw [splineOn_zero, splineOn_zero]
      have hip : i < insertPos K τ := by omega
      rw [knotAt_insertKnot_lt K τ hip, knotAt_insertKnot_lt K τ hlt]
  · -- shift region: p ≤ i
    have hge : insertPos K τ ≤ i := by omega
    have hnotle : ¬ i + 1 < insertPos K τ := by omega
    have ha : aCoeff K τ i 0 = 0 := by simp [aCoeff, hnotle, hge]
    have hb : bCoeff K τ i 0 = 1 := by simp [bCoeff, hnotle, hge]
    rw [ha, hb, zero_mul, one_mul, zero_add]
    rw [splineOn_zero, splineOn_zero]
    have hip : insertPos K τ < i + 1 := by omega
    have hile : i + 1 ≤ n := by omega
    have hip2 : insertPos K τ < i + 2 := by omega
    have hile2 : i + 2 ≤ n := hbound
    have h1 : knotAt (insertKnot K τ) (i + 1) = knotAt K i := by
      simpa using (knotAt_insertKnot_gt K τ hip hile)
    have h2 : knotAt (insertKnot K τ) (i + 2) = knotAt K (i + 1) := by
      simpa using (knotAt_insertKnot_gt K τ hip2 hile2)
    rw [h1, h2]
end ColomboGeneralK2.Odd
