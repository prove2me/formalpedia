-- Prove2me | solution 1 for ColomboGeneralK2.Odd.betaColumns_pairIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:28:34.475255+00:00
-- url     : https://prove2.me/submissions/f05dd421-7bcd-41c0-9866-b57ca3b6550e

import Definitions.hex_9b.hex_c9.Def_ColomboGeneralK2_OddDeBruijnAnalyticTargets
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Definitions.hex_5d.hex_89.Def_ColomboGeneralK2_OddBetaIntegral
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


section
namespace ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators
noncomputable section
private theorem beta_kernel_as_indicator (r : Nat) {a b t : Real} (_hab : a < b) :
    truncPow r (t - a) * truncPow r (b - t) =
      Set.indicator (Set.Ioo a b) (fun u : Real => (u - a) ^ r * (b - u) ^ r) t := by
  by_cases ht : t ∈ Set.Ioo a b
  · rw [Set.indicator_of_mem ht]
    rw [truncPow_of_pos (by linarith [ht.1]), truncPow_of_pos (by linarith [ht.2])]
  · rw [Set.indicator_of_notMem ht]
    by_cases hta : t ≤ a
    · rw [truncPow_of_nonpos (by linarith)]
      simp
    · have hat : a < t := lt_of_not_ge hta
      have hbt : b ≤ t := le_of_not_gt (fun htb => ht ⟨hat, htb⟩)
      have hzero : truncPow r (b - t) = 0 := truncPow_of_nonpos (by linarith)
      rw [hzero]
      simp
private theorem beta_kernel_as_indicator_eq_zero (r : Nat) {a b t : Real} (hba : b ≤ a) :
    truncPow r (t - a) * truncPow r (b - t) = 0 := by
  by_cases hta : t ≤ a
  · rw [truncPow_of_nonpos (by linarith)]
    simp
  · have hat : a < t := lt_of_not_ge hta
    have hbt : b - t ≤ 0 := by linarith
    rw [truncPow_of_nonpos hbt]
    simp
private theorem beta_kernel_integrable (r : Nat) (a b : Real) :
    Integrable (fun t => truncPow r (t - a) * truncPow r (b - t)) := by
  rcases lt_or_ge a b with hab | hba
  · let g : Real → Real := fun t => (t - a) ^ r * (b - t) ^ r
    have hg : IntegrableOn g (Set.Ioo a b) := by
      apply ((continuous_id.sub continuous_const).pow r).mul
        ((continuous_const.sub continuous_id).pow r) |>.continuousOn.integrableOn_Icc
        |>.mono_set Set.Ioo_subset_Icc_self
    have hfg : (fun t => truncPow r (t - a) * truncPow r (b - t)) =
        Set.indicator (Set.Ioo a b) g := by
      funext t
      exact beta_kernel_as_indicator r hab
    rw [hfg]
    exact hg.integrable_indicator measurableSet_Ioo
  · have hz : (fun t => truncPow r (t - a) * truncPow r (b - t)) = fun _ => 0 := by
      funext t
      exact beta_kernel_as_indicator_eq_zero r hba
    rw [hz]
    exact integrable_zero Real Real volume
end
end ColomboGeneralK2.Odd
end

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m : Nat} (r : Nat)
    (x : Fin (2 * m) → Real) :
    PairIntegrable volume (betaColumns r x) := by
  intro i j
  simpa [betaColumns, leftKernel, rightKernel] using
    beta_kernel_integrable r (x i) (x j)
end ColomboGeneralK2.Odd
