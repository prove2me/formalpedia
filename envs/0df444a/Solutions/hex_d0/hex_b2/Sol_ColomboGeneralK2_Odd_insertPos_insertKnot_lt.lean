-- Prove2me | solution 1 for ColomboGeneralK2.Odd.insertPos_insertKnot_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:39:51.120169+00:00
-- url     : https://prove2.me/submissions/89fc3cc9-5652-4eef-a95e-676efc6e5755

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_65.hex_7f.Def_ColomboGeneralK2_OddBSplineCollocation
import Theorems.hex_5f.hex_bd.Thm_ColomboGeneralK2_Odd_TwoFanData_mergeOpenIndex_val
import Theorems.hex_26.hex_e0.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_mergeOpenIndex
import Theorems.hex_c9.hex_f7.Thm_ColomboGeneralK2_Odd_betaColumns_one
import Theorems.hex_0c.hex_4d.Thm_ColomboGeneralK2_Odd_betaColumns_zero
import Theorems.hex_64.hex_71.Thm_ColomboGeneralK2_Odd_betaConstant_one
import Theorems.hex_cd.hex_44.Thm_ColomboGeneralK2_Odd_betaConstant_two
import Theorems.hex_ea.hex_39.Thm_ColomboGeneralK2_Odd_betaConstant_zero
import Theorems.hex_9e.hex_f5.Thm_ColomboGeneralK2_Odd_card_fin_below
import Theorems.hex_a9.hex_a0.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_one
import Theorems.hex_38.hex_53.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_three
import Theorems.hex_0c.hex_3c.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_two
import Theorems.hex_e1.hex_26.Thm_ColomboGeneralK2_Odd_groupingSign_one
import Theorems.hex_07.hex_07.Thm_ColomboGeneralK2_Odd_groupingSign_three
import Theorems.hex_76.hex_a2.Thm_ColomboGeneralK2_Odd_groupingSign_two
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
import Theorems.hex_e1.hex_79.Thm_ColomboGeneralK2_Odd_insertKnot_eq_knotAt
import Theorems.hex_21.hex_3e.Thm_ColomboGeneralK2_Odd_insertPos_lt_iff
import Theorems.hex_d1.hex_59.Thm_ColomboGeneralK2_Odd_insertPos_lt_of_lt
import Theorems.hex_11.hex_bf.Thm_ColomboGeneralK2_Odd_knotAt_ge
import Theorems.hex_a8.hex_4e.Thm_ColomboGeneralK2_Odd_knotAt_insertKnot_eq
import Theorems.hex_63.hex_64.Thm_ColomboGeneralK2_Odd_knotAt_insertKnot_gt
import Theorems.hex_7f.hex_aa.Thm_ColomboGeneralK2_Odd_knotAt_insertKnot_lt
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
    (σ τ : ℝ) (hστ : σ < τ) :
    insertPos (insertKnot K σ) τ = insertPos K τ + 1 := by
  have hpσ : insertPos K σ ≤ insertPos K τ := by
    unfold insertPos
    refine Finset.card_le_card ?_
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, lt_trans hi.2 hστ⟩
  have hS : (Finset.univ.filter (fun i : Fin (n + 1) => (insertKnot K σ) i < τ)) =
      Finset.univ.filter (fun i : Fin (n + 1) => (i : Nat) ≤ insertPos K τ) := by
    ext i
    constructor
    · intro hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hvi : (insertKnot K σ) i < τ := (Finset.mem_filter.mp hi).2
      rw [insertKnot_eq_knotAt K σ i] at hvi
      by_cases h1 : (i : Nat) < insertPos K σ
      · rw [knotAt_insertKnot_lt K σ h1] at hvi
        have hin : (i : Nat) < n := lt_of_lt_of_le h1 (insertPos_le K σ)
        rw [knotAt_lt K (i : Nat) hin] at hvi
        have hiτ : (i : Nat) < insertPos K τ := (insertPos_lt_iff hK τ ⟨(i : Nat), hin⟩).mp hvi
        omega
      · by_cases h2 : (i : Nat) = insertPos K σ
        · rw [h2, knotAt_insertKnot_eq] at hvi
          omega
        · have h3 : insertPos K σ < (i : Nat) := by omega
          have hle : (i : Nat) ≤ n := by omega
          rw [knotAt_insertKnot_gt K σ h3 hle] at hvi
          have hin : (i : Nat) - 1 < n := by omega
          rw [knotAt_lt K ((i : Nat) - 1) hin] at hvi
          have hiτ : (i : Nat) - 1 < insertPos K τ :=
            (insertPos_lt_iff hK τ ⟨(i : Nat) - 1, hin⟩).mp hvi
          have hi' : (i : Nat) < insertPos K τ + 1 :=
            (Nat.sub_lt_iff_lt_add (by omega : 1 ≤ (i : Nat))).mp hiτ
          omega
    · intro hi
      have hiτ : (i : Nat) ≤ insertPos K τ := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_cases h1 : (i : Nat) < insertPos K σ
      · have hin : (i : Nat) < n := lt_of_lt_of_le h1 (insertPos_le K σ)
        have hKσ : K ⟨(i : Nat), hin⟩ < σ := insertPos_lt_of_lt hK σ h1
        rw [insertKnot_eq_knotAt K σ i, knotAt_insertKnot_lt K σ h1, knotAt_lt K (i : Nat) hin]
        exact lt_trans hKσ hστ
      · by_cases h2 : (i : Nat) = insertPos K σ
        · rw [insertKnot_eq_knotAt K σ i, h2, knotAt_insertKnot_eq]
          exact hστ
        · have h3 : insertPos K σ < (i : Nat) := by omega
          have hle : (i : Nat) ≤ n := by omega
          have hin : (i : Nat) - 1 < n := by omega
          have hi1 : (i : Nat) - 1 < insertPos K τ := by
            rw [Nat.sub_lt_iff_lt_add (by omega : 1 ≤ (i : Nat))]
            omega
          have hKτ : K ⟨(i : Nat) - 1, hin⟩ < τ := insertPos_lt_of_lt hK τ hi1
          rw [insertKnot_eq_knotAt K σ i, knotAt_insertKnot_gt K σ h3 hle,
            knotAt_lt K ((i : Nat) - 1) hin]
          exact hKτ
  unfold insertPos
  rw [hS]
  rw [show (Finset.univ.filter (fun i : Fin (n + 1) => (i : Nat) ≤ insertPos K τ)) =
      Finset.univ.filter (fun i : Fin (n + 1) => (i : Nat) < insertPos K τ + 1) by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_univ _, Nat.lt_succ_of_le h.2⟩,
      fun h => ⟨Finset.mem_univ _, Nat.le_of_lt_succ h.2⟩⟩]
  exact card_fin_below (n + 1) (insertPos K τ + 1) (by
    have hp := insertPos_le K τ
    omega)
end ColomboGeneralK2.Odd
