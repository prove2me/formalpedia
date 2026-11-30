-- Prove2me | solution 1 for ColomboGeneralK2.Odd.centralSimplex_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:23:50.674735+00:00
-- url     : https://prove2.me/submissions/44f0b5b2-3e08-4109-b17f-5ee93d96c69e

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Mathlib.MeasureTheory.Measure.OpenPos
import Definitions.hex_93.hex_3f.Def_ColomboGeneralK2_OddCentralSimplex
import Theorems.hex_ed.hex_4b.Thm_ColomboGeneralK2_Odd_firstIndex_val
import Theorems.hex_12.hex_f9.Thm_ColomboGeneralK2_Odd_lastIndex_val
import Theorems.hex_cb.hex_d5.Thm_ColomboGeneralK2_Odd_grouped_half_gap
import Theorems.hex_c9.hex_f7.Thm_ColomboGeneralK2_Odd_betaColumns_one
import Theorems.hex_0c.hex_4d.Thm_ColomboGeneralK2_Odd_betaColumns_zero
import Theorems.hex_64.hex_71.Thm_ColomboGeneralK2_Odd_betaConstant_one
import Theorems.hex_cd.hex_44.Thm_ColomboGeneralK2_Odd_betaConstant_two
import Theorems.hex_ea.hex_39.Thm_ColomboGeneralK2_Odd_betaConstant_zero
import Theorems.hex_dd.hex_82.Thm_ColomboGeneralK2_Odd_coordinateDifference_apply
import Theorems.hex_a9.hex_a0.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_one
import Theorems.hex_38.hex_53.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_three
import Theorems.hex_0c.hex_3c.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_two
import Theorems.hex_e1.hex_26.Thm_ColomboGeneralK2_Odd_groupingSign_one
import Theorems.hex_07.hex_07.Thm_ColomboGeneralK2_Odd_groupingSign_three
import Theorems.hex_76.hex_a2.Thm_ColomboGeneralK2_Odd_groupingSign_two
import Theorems.hex_04.hex_16.Thm_ColomboGeneralK2_Odd_pairWedge_betaColumns
import Theorems.hex_62.hex_8c.Thm_ColomboGeneralK2_Odd_splitDet_self
import Theorems.hex_2f.hex_47.Thm_ColomboGeneralK2_Odd_splitMatrix_self
import Theorems.hex_7a.hex_30.Thm_ColomboGeneralK2_Odd_truncPow_of_nonpos
import Theorems.hex_f4.hex_3f.Thm_ColomboGeneralK2_Odd_truncPow_of_pos
import Theorems.hex_d2.hex_db.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_ne
import Theorems.hex_af.hex_98.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_same
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_32.hex_5e.Thm_ColomboGeneralK2_finsetPairedShuffle_sign
import Theorems.hex_7b.hex_5a.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_det_one
import Theorems.hex_1d.hex_00.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_det_three
import Theorems.hex_c9.hex_51.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_det_two
import Theorems.hex_ce.hex_a2.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_left
import Theorems.hex_bf.hex_bd.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_right
import Theorems.hex_71.hex_1b.Thm_ColomboGeneralK2_naturalFinsetShuffle_sign
import Theorems.hex_a5.hex_86.Thm_ColomboGeneralK2_pairColumnEquiv_left_val
import Theorems.hex_9c.hex_81.Thm_ColomboGeneralK2_pairColumnEquiv_right_val
import Theorems.hex_76.hex_79.Thm_ColomboGeneralK2_perfectShufflePerm_grouped_left
import Theorems.hex_72.hex_10.Thm_ColomboGeneralK2_perfectShufflePerm_grouped_right
import Theorems.hex_77.hex_5e.Thm_ColomboGeneralK2_perfectShufflePerm_sign_one
import Theorems.hex_87.hex_43.Thm_ColomboGeneralK2_perfectShufflePerm_sign_three
import Theorems.hex_c9.hex_67.Thm_ColomboGeneralK2_perfectShufflePerm_sign_two
import Theorems.hex_3c.hex_2c.Thm_ColomboGeneralK2_selectedComplementPairEquiv_apply_left
import Theorems.hex_66.hex_e3.Thm_ColomboGeneralK2_selectedComplementPairEquiv_apply_right
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
import Theorems.hex_ec.hex_eb.Thm_ColomboGeneralK2_sumSideEquiv_inl
import Theorems.hex_9b.hex_41.Thm_ColomboGeneralK2_sumSideEquiv_inr
attribute [local simp] ColomboGeneralK2.Odd.betaColumns_one
attribute [local simp] ColomboGeneralK2.Odd.betaColumns_zero
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_one
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_two
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_zero
attribute [local simp] ColomboGeneralK2.Odd.coordinateDifference_apply
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_one
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_three
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_two
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_one
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_three
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_two
attribute [local simp] ColomboGeneralK2.Odd.pairWedge_betaColumns
attribute [local simp] ColomboGeneralK2.Odd.splitDet_self
attribute [local simp] ColomboGeneralK2.Odd.splitMatrix_self
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_nonpos
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_pos
attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_ne
attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_same
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.finsetPairedShuffle_sign
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_det_one
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_det_three
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_det_two
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_left
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_right
attribute [local simp] ColomboGeneralK2.naturalFinsetShuffle_sign
attribute [local simp] ColomboGeneralK2.pairColumnEquiv_left_val
attribute [local simp] ColomboGeneralK2.pairColumnEquiv_right_val
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_grouped_left
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_grouped_right
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_sign_one
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_sign_three
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_sign_two
attribute [local simp] ColomboGeneralK2.selectedComplementPairEquiv_apply_left
attribute [local simp] ColomboGeneralK2.selectedComplementPairEquiv_apply_right
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.sumSideEquiv_inl
attribute [local simp] ColomboGeneralK2.sumSideEquiv_inr


attribute [local simp] ColomboGeneralK2.Odd.firstIndex_val
attribute [local simp] ColomboGeneralK2.Odd.lastIndex_val

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m : Nat} (hm : 0 < m)
    {x : Fin (2 * m) → Real} (hx : StrictMono x) :
    (centralSimplex x).Nonempty := by
  let a := x (groupedColumnEquiv m (Sum.inl (lastIndex hm)))
  let b := x (groupedColumnEquiv m (Sum.inr (firstIndex hm)))
  have hab : a < b := grouped_half_gap hm hx
  let t : Fin m → Real := fun q ↦
    a + (((q : Nat) + 1 : Nat) : Real) / (m + 1 : Nat) * (b - a)
  refine ⟨t, ?_, ?_⟩
  · intro i j hij
    have hden : (0 : Real) < (m + 1 : Nat) := by positivity
    have hnum : (((i : Nat) + 1 : Nat) : Real) <
        (((j : Nat) + 1 : Nat) : Real) := by
      norm_cast
      omega
    dsimp [t]
    have hgap : 0 < b - a := sub_pos.mpr hab
    nlinarith [div_lt_div_of_pos_right hnum hden]
  · intro i q
    have hden : (0 : Real) < (m + 1 : Nat) := by positivity
    have hqpos : (0 : Real) < (((q : Nat) + 1 : Nat) : Real) := by positivity
    have hqle : (((q : Nat) + 1 : Nat) : Real) < (m + 1 : Nat) := by
      exact_mod_cast Nat.succ_lt_succ q.isLt
    have hcoefpos : 0 <
        ((((q : Nat) + 1 : Nat) : Real) / (m + 1 : Nat)) :=
      div_pos hqpos hden
    have hcoeflt :
        ((((q : Nat) + 1 : Nat) : Real) / (m + 1 : Nat)) < 1 := by
      simpa using div_lt_one hden |>.mpr hqle
    have hgap : 0 < b - a := sub_pos.mpr hab
    have hat : a < t q := by
      dsimp [t]
      nlinarith
    have htb : t q < b := by
      dsimp [t]
      nlinarith
    constructor
    · exact lt_of_le_of_lt (hx.monotone (by
        change ((groupedPairColumnEquiv m (Sum.inl i) : Fin (2 * m)) : Nat) ≤
          ((groupedPairColumnEquiv m (Sum.inl (lastIndex hm)) :
            Fin (2 * m)) : Nat)
        rw [groupedPairColumnEquiv_left_val, groupedPairColumnEquiv_left_val]
        simp
        omega)) hat
    · exact lt_of_lt_of_le htb (hx.monotone (by
        change ((groupedPairColumnEquiv m (Sum.inr (firstIndex hm)) :
            Fin (2 * m)) : Nat) ≤
          ((groupedPairColumnEquiv m (Sum.inr i) : Fin (2 * m)) : Nat)
        rw [groupedPairColumnEquiv_right_val, groupedPairColumnEquiv_right_val]
        simp))
end ColomboGeneralK2.Odd
