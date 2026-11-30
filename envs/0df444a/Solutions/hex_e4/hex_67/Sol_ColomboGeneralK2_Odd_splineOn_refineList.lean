-- Prove2me | solution 1 for ColomboGeneralK2.Odd.splineOn_refineList
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:40:54.932034+00:00
-- url     : https://prove2.me/submissions/1c48b1b1-1ea9-4147-9fe2-ee76994e5ea8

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
import Theorems.hex_a2.hex_b2.Thm_ColomboGeneralK2_Odd_insertList_nil_knotAt
import Theorems.hex_68.hex_68.Thm_ColomboGeneralK2_Odd_insertList_cons_knotAt
import Theorems.hex_0e.hex_1f.Thm_ColomboGeneralK2_Odd_refineList_cons_apply
import Theorems.hex_b7.hex_19.Thm_P2M_ColomboGeneralK2_Odd_splineOn_congr__9fa8d1a71804
import Theorems.hex_5f.hex_bd.Thm_ColomboGeneralK2_Odd_TwoFanData_mergeOpenIndex_val
import Theorems.hex_26.hex_e0.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_mergeOpenIndex
import Theorems.hex_c9.hex_f7.Thm_ColomboGeneralK2_Odd_betaColumns_one
import Theorems.hex_0c.hex_4d.Thm_ColomboGeneralK2_Odd_betaColumns_zero
import Theorems.hex_64.hex_71.Thm_ColomboGeneralK2_Odd_betaConstant_one
import Theorems.hex_cd.hex_44.Thm_ColomboGeneralK2_Odd_betaConstant_two
import Theorems.hex_ea.hex_39.Thm_ColomboGeneralK2_Odd_betaConstant_zero
import Theorems.hex_92.hex_f2.Thm_ColomboGeneralK2_Odd_boehmIdentity
import Theorems.hex_a9.hex_a0.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_one
import Theorems.hex_38.hex_53.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_three
import Theorems.hex_0c.hex_3c.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_two
import Theorems.hex_e1.hex_26.Thm_ColomboGeneralK2_Odd_groupingSign_one
import Theorems.hex_07.hex_07.Thm_ColomboGeneralK2_Odd_groupingSign_three
import Theorems.hex_76.hex_a2.Thm_ColomboGeneralK2_Odd_groupingSign_two
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
import Theorems.hex_73.hex_fd.Thm_ColomboGeneralK2_Odd_insertKnot_mono
import Theorems.hex_11.hex_bf.Thm_ColomboGeneralK2_Odd_knotAt_ge
import Theorems.hex_c9.hex_b0.Thm_ColomboGeneralK2_Odd_knotAt_lt
import Theorems.hex_04.hex_16.Thm_ColomboGeneralK2_Odd_pairWedge_betaColumns
import Theorems.hex_00.hex_7a.Thm_ColomboGeneralK2_Odd_splineOn_congr
import Theorems.hex_18.hex_a6.Thm_ColomboGeneralK2_Odd_splineOn_succ
import Theorems.hex_84.hex_de.Thm_ColomboGeneralK2_Odd_splineOn_zero
import Theorems.hex_79.hex_51.Thm_ColomboGeneralK2_Odd_sum_finCast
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
theorem _root_.solution : ∀ {n : Nat} [NeZero n] (K : Fin n → ℝ) (hK : Monotone K),
    (L : List ℝ) → (k : Nat) → (i : Nat) → (hi : i < n - k - 1) → (y : ℝ) →
    splineOn K i k y = ∑ j : Fin (n + L.length - k - 1),
      refineList L K k ⟨i, hi⟩ j * splineOn (insertList L K) (j : Nat) k y := by
  intro n _ K hK L
  induction L generalizing n K hK with
  | nil =>
      intro k i hi y
      have hnil : knotAt (insertList [] K) = knotAt K := insertList_nil_knotAt K
      have hi' : i < n + 0 - k - 1 := by omega
      calc
        splineOn K i k y
            = ∑ j : Fin (n + 0 - k - 1),
                (if (j : Nat) = (i : Nat) then (1 : ℝ) else 0) * splineOn K (j : Nat) k y := by
                rw [Finset.sum_eq_single ⟨i, hi'⟩]
                · simp
                · intro b hb hne
                  have hne' : (b : Nat) ≠ (i : Nat) := by
                    intro h
                    exact hne (Fin.ext h)
                  simp [hne']
                · intro h
                  simp at h
            _ = ∑ j : Fin (n + 0 - k - 1),
                refineList [] K k ⟨i, hi⟩ j * splineOn (insertList [] K) (j : Nat) k y := by
                apply Finset.sum_congr rfl
                intro j _
                simp [refineList]
                rw [splineOn_congr hnil]
  | cons τ L' ih =>
      intro k i hi y
      have hboehm := boehmIdentity hK τ i k y (by omega : i + k + 2 ≤ n)
      have hcons : knotAt (insertList (τ :: L') K) = knotAt (insertList L' (insertKnot K τ)) :=
        insertList_cons_knotAt K τ L'
      have hiL : i < (n + 1) - k - 1 := by omega
      have hiR : i + 1 < (n + 1) - k - 1 := by omega
      have hihL : splineOn (insertKnot K τ) i k y =
          ∑ j : Fin ((n + 1) + L'.length - k - 1),
            refineList L' (insertKnot K τ) k ⟨i, hiL⟩ j *
              splineOn (insertList L' (insertKnot K τ)) (j : Nat) k y :=
        ih (n := n + 1) (K := insertKnot K τ) (hK := insertKnot_mono hK τ) k i hiL y
      have hihR : splineOn (insertKnot K τ) (i + 1) k y =
          ∑ j : Fin ((n + 1) + L'.length - k - 1),
            refineList L' (insertKnot K τ) k ⟨i + 1, hiR⟩ j *
              splineOn (insertList L' (insertKnot K τ)) (j : Nat) k y :=
        ih (n := n + 1) (K := insertKnot K τ) (hK := insertKnot_mono hK τ) k (i + 1) hiR y
      calc
        splineOn K i k y
            = aCoeff K τ i k * splineOn (insertKnot K τ) i k y +
                bCoeff K τ i k * splineOn (insertKnot K τ) (i + 1) k y := hboehm
        _ = aCoeff K τ i k *
              (∑ j : Fin ((n + 1) + L'.length - k - 1),
                refineList L' (insertKnot K τ) k ⟨i, hiL⟩ j *
                  splineOn (insertList L' (insertKnot K τ)) (j : Nat) k y) +
            bCoeff K τ i k *
              (∑ j : Fin ((n + 1) + L'.length - k - 1),
                refineList L' (insertKnot K τ) k ⟨i + 1, hiR⟩ j *
                  splineOn (insertList L' (insertKnot K τ)) (j : Nat) k y) := by
              rw [hihL, hihR]
        _ = ∑ j : Fin ((n + 1) + L'.length - k - 1),
              (aCoeff K τ i k * refineList L' (insertKnot K τ) k ⟨i, hiL⟩ j +
                bCoeff K τ i k * refineList L' (insertKnot K τ) k ⟨i + 1, hiR⟩ j) *
                splineOn (insertList L' (insertKnot K τ)) (j : Nat) k y := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro j _
              ring
        _ = ∑ j : Fin (n + (τ :: L').length - k - 1),
              refineList (τ :: L') K k ⟨i, hi⟩ j *
                splineOn (insertList (τ :: L') K) (j : Nat) k y := by
              have hlen : (n + 1) + L'.length - k - 1 = n + (τ :: L').length - k - 1 := by
                simp only [List.length_cons]
                omega
              rw [sum_finCast hlen.symm (fun j : Fin (n + (τ :: L').length - k - 1) ↦
                refineList (τ :: L') K k ⟨i, hi⟩ j *
                  splineOn (insertList (τ :: L') K) (j : Nat) k y)]
              apply Finset.sum_congr rfl
              intro j _
              have hj' : (j : Nat) < n + (τ :: L').length - k - 1 := by
                exact lt_of_lt_of_le j.isLt (by
                  simp only [List.length_cons]
                  exact Nat.sub_le_sub_right (Nat.sub_le_sub_right (by omega) k) 1)
              rw [refineList_cons_apply K τ L' k i hi hiL hiR j hj']
              rw [splineOn_congr' hcons.symm (j : Nat) k y]
end ColomboGeneralK2.Odd
