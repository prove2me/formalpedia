-- Prove2me | solution 2 for ColomboGeneralK2.Odd.eqCount_insertKnot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:38:34.956427+00:00
-- url     : https://prove2.me/submissions/60764da7-6d01-4135-b4d2-9dd3530756fb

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
import Theorems.hex_a9.hex_a0.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_one
import Theorems.hex_38.hex_53.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_three
import Theorems.hex_0c.hex_3c.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_two
import Theorems.hex_e1.hex_26.Thm_ColomboGeneralK2_Odd_groupingSign_one
import Theorems.hex_07.hex_07.Thm_ColomboGeneralK2_Odd_groupingSign_three
import Theorems.hex_76.hex_a2.Thm_ColomboGeneralK2_Odd_groupingSign_two
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
import Theorems.hex_e1.hex_79.Thm_ColomboGeneralK2_Odd_insertKnot_eq_knotAt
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
theorem _root_.solution {n : Nat} [NeZero n] (K : Fin n → ℝ) (σ τ : ℝ) :
    eqCount (insertKnot K σ) τ = eqCount K τ + (if σ = τ then 1 else 0) := by
  have hcardS : (Finset.univ.filter (fun i : Fin (n + 1) => (insertKnot K σ) i = τ)).card =
      ∑ i : Fin (n + 1), (if (insertKnot K σ) i = τ then (1 : Nat) else 0) := by
    rw [Finset.card_filter]
  have hp : insertPos K σ < n + 1 := Nat.lt_succ_of_le (insertPos_le K σ)
  calc
    eqCount (insertKnot K σ) τ
        = ∑ i : Fin (n + 1), (if (insertKnot K σ) i = τ then (1 : Nat) else 0) := by
            unfold eqCount
            rw [hcardS]
        _ = (if σ = τ then 1 else 0) + ∑ j : Fin n, (if K j = τ then 1 else 0) := by
            rw [Fin.sum_univ_succAbove (f := fun i : Fin (n + 1) =>
              if (insertKnot K σ) i = τ then (1 : Nat) else 0) (x := ⟨insertPos K σ, hp⟩)]
            have hval : (if (insertKnot K σ) ⟨insertPos K σ, hp⟩ = τ then 1 else 0) =
                (if σ = τ then 1 else 0) := by
              have hσ : (insertKnot K σ) ⟨insertPos K σ, hp⟩ = σ := by
                rw [insertKnot_eq_knotAt K σ ⟨insertPos K σ, hp⟩]
                rw [knotAt_insertKnot_eq]
              rw [hσ]
            rw [hval]
            congr 1
            apply Finset.sum_congr rfl
            intro j _
            have hsucc : (insertKnot K σ) ((⟨insertPos K σ, hp⟩ : Fin (n + 1)).succAbove j) = K j := by
              rw [insertKnot_eq_knotAt K σ ((⟨insertPos K σ, hp⟩ : Fin (n + 1)).succAbove j)]
              by_cases hj : (j : Nat) < insertPos K σ
              · have hv : (((⟨insertPos K σ, hp⟩ : Fin (n + 1)).succAbove j : Fin (n + 1))).val = (j : Nat) := by
                  simp [Fin.succAbove, Fin.lt_iff_val_lt_val, hj]
                rw [hv]
                rw [knotAt_insertKnot_lt K σ hj, knotAt_lt K (j : Nat) j.isLt]
              · have hv : (((⟨insertPos K σ, hp⟩ : Fin (n + 1)).succAbove j : Fin (n + 1))).val = (j : Nat) + 1 := by
                  simp [Fin.succAbove, Fin.lt_iff_val_lt_val, hj]
                rw [hv]
                rw [knotAt_insertKnot_gt K σ (by omega) (by omega : (j : Nat) + 1 ≤ n)]
                rw [knotAt_lt K ((j : Nat) + 1 - 1) (by simpa using j.isLt)]
                rfl
            rw [hsucc]
        _ = eqCount K τ + (if σ = τ then 1 else 0) := by
            unfold eqCount
            rw [Finset.card_filter]
            rw [Nat.add_comm]
end ColomboGeneralK2.Odd
