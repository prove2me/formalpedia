-- Prove2me | solution 1 for ColomboGeneralK2.Odd.paper_marsden_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:38:26.934133+00:00
-- url     : https://prove2.me/submissions/799e8869-1fa1-4d93-8b3f-17702f0947ce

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
import Theorems.hex_18.hex_a6.Thm_ColomboGeneralK2_Odd_splineOn_succ
import Theorems.hex_84.hex_de.Thm_ColomboGeneralK2_Odd_splineOn_zero
import Theorems.hex_79.hex_51.Thm_ColomboGeneralK2_Odd_sum_finCast
import Theorems.hex_9d.hex_5e.Thm_ColomboGeneralK2_Odd_marsden_identity
import Theorems.hex_b4.hex_73.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_mono
import Theorems.hex_a2.hex_32.Thm_ColomboGeneralK2_Odd_paper_marsden_region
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
theorem _root_.solution {m : Nat} (D : TwoFanData m) (hm : 3 ≤ m) (t y : ℝ)
    (hy : D.leftAnchor < y ∧ y < D.rightAnchor) :
    (t - y) ^ (m - 2) =
      ∑ i : Fin (3 * m - 1),
        (∏ h : Fin (m - 2), (t - D.openKnot (D.slideIndex i h))) * paperBSpline D i y := by
  letI : NeZero (4 * m - 2) := ⟨by have hm' := D.hm; omega⟩
  have hd : m - 2 + 1 ≤ 4 * m - 2 := by have hm' := D.hm; omega
  have hreg' := paper_marsden_region D hm hy
  have hreg : knotAt D.openKnot (m - 2) ≤ y ∧ y < knotAt D.openKnot (4 * m - 2 - (m - 2) - 1) := by
    constructor
    · have hlt : m - 2 < 4 * m - 2 := by have hm' := D.hm; omega
      simpa [knotAt, hlt, hreg'.1]
    · have hlt : 4 * m - 2 - (m - 2) - 1 < 4 * m - 2 := by
        have hm' := D.hm
        omega
      simpa [knotAt, hlt, hreg'.2]
  have hmid := marsden_identity D.openKnot_mono (m - 2) hd t y hreg
  have hmid' : (t - y) ^ (m - 2) =
      ∑ i : Fin (3 * m - 1),
        (∏ h : Fin (m - 2), (t - knotAt D.openKnot ((i : Nat) + (h : Nat) + 1))) *
          paperBSpline D i y := by
    have hcast := sum_finCast (by omega : 4 * m - 2 - (m - 2) - 1 = 3 * m - 1)
      (fun i : Fin (4 * m - 2 - (m - 2) - 1) ↦ marsdenPsi D.openKnot (m - 2) (i : Nat) t *
        splineOn D.openKnot (i : Nat) (m - 2) y)
    rw [hmid, hcast]
    apply Finset.sum_congr rfl
    intro i _
    simp [paperBSpline, marsdenPsi]
  apply hmid'.trans
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg₂ (fun a b ↦ a * b)
  · apply Finset.prod_congr rfl
    intro h _
    have hlt : (i : Nat) + (h : Nat) + 1 < 4 * m - 2 := by
      have hi := i.isLt
      have hh := h.isLt
      have hm' := D.hm
      omega
    simp [knotAt, hlt, TwoFanData.slideIndex]
  · rfl
end ColomboGeneralK2.Odd
