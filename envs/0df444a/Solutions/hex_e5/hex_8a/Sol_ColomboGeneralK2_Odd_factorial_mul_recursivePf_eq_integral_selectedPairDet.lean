-- Prove2me | solution 1 for ColomboGeneralK2.Odd.factorial_mul_recursivePf_eq_integral_selectedPairDet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:21:06.608431+00:00
-- url     : https://prove2.me/submissions/9c4ce10f-fdd8-473e-9e50-b70ceaf1c8c2

import Definitions.hex_9b.hex_c9.Def_ColomboGeneralK2_OddDeBruijnAnalyticTargets
import Definitions.hex_62.hex_ea.Def_ColomboGeneralK2_OddDeBruijnIntegral
import Theorems.hex_dd.hex_ca.Thm_ColomboGeneralK2_Odd_pairIntegrable_eraseFirstPartnerRows
import Theorems.hex_6c.hex_88.Thm_ColomboGeneralK2_Odd_integral_selectedPairDet_ofFn_succ
import Theorems.hex_2e.hex_f9.Thm_ColomboGeneralK2_Odd_integral_pairWedge_eraseFirstPartnerRows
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
import Theorems.hex_04.hex_16.Thm_ColomboGeneralK2_Odd_pairWedge_betaColumns
import Theorems.hex_7a.hex_30.Thm_ColomboGeneralK2_Odd_truncPow_of_nonpos
import Theorems.hex_f4.hex_3f.Thm_ColomboGeneralK2_Odd_truncPow_of_pos
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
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
attribute [local simp] ColomboGeneralK2.Odd.pairWedge_betaColumns
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_nonpos
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_pos
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply



set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {X : Type*} [MeasurableSpace X] (mu : Measure X)
namespace ColomboGeneralK2.Odd
theorem _root_.solution [SigmaFinite mu] : ∀ {m : Nat}
    (Z : X → Fin (2 * m) → Fin 2 → Real), PairIntegrable mu Z →
      (Nat.factorial m : Real) *
          recursivePf m (fun i j ↦ ∫ x, pairWedge Z x i j ∂mu) =
        ∫ t : Fin m → X, selectedPairDet Z (List.Vector.ofFn t)
          ∂(Measure.pi fun _ : Fin m ↦ mu) := by
  intro m
  induction m with
  | zero =>
      intro Z hZ
      simp [recursivePf, selectedPairDet, measureReal_def]
  | succ n ih =>
      intro Z hZ
      rw [integral_selectedPairDet_ofFn_succ mu Z hZ]
      simp_rw [← ih (eraseFirstPartnerRows Z _)
        (pairIntegrable_eraseFirstPartnerRows mu hZ _)]
      simp only [recursivePf, Nat.factorial_succ]
      simp_rw [integral_pairWedge_eraseFirstPartnerRows mu]
      rw [Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [Finset.mul_sum]
      apply Fintype.sum_congr
      intro k
      push_cast
      ring
end ColomboGeneralK2.Odd
