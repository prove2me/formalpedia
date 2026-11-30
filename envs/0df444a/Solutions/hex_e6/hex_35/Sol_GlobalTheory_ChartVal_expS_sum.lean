-- Prove2me | solution 1 for GlobalTheory.ChartVal.expS_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:24:58.945101+00:00
-- url     : https://prove2.me/submissions/51c42e58-bd7f-482c-b251-c15e628e495d

import Mathlib
import Definitions.hex_d4.hex_10.Def_Development_AbelianVarietyTheory_Definitions_TwoChartAtlas_AdditionLawSecondIdentity
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_71.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_GermExpAddAndEvConst
import Definitions.hex_01.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesJetEqCalculusStatement
import Definitions.hex_a3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetEqFormalExpIffAndExistsLogStatement
import Definitions.hex_a9.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ConstantCoeffInvariantPolyOperatorJetEqStatement
import Definitions.hex_91.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_InvariantPolyOperatorCopiesTransportedLawStatement
import Definitions.hex_c9.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalChartJetRelUnitOneOnAxesStatement
import Definitions.hex_cf.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CanonicalGaugeDifferenceBiadditiveJetStatement
import Definitions.hex_c8.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsBiadditiveSeriesJetEqOfBiadditiveJetStatement
import Definitions.hex_a8.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsCanonicalGaugeSubBiadditiveStatement
import Definitions.hex_da.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_HarmonicValueCopiesGaugeIndependentStatement
import Definitions.hex_b2.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_HarmonicValuesEqOfRelatedBiextensions
import Theorems.hex_45.hex_aa.Thm_GlobalTheory_ChartVal_expS_zero
import Theorems.hex_32.hex_60.Thm_GlobalTheory_ChartCmp_GaugeDiff_expS_zero
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_94.hex_7d.Thm_GlobalTheory_FormalInv_substAlgEquiv_apply
import Theorems.hex_e5.hex_53.Thm_GlobalTheory_FormalInv_substAlgEquiv_symm_apply
import Theorems.hex_71.hex_05.Thm_GlobalTheory_FormalInv_sumFamily_inl
import Theorems.hex_49.hex_3c.Thm_GlobalTheory_FormalInv_sumFamily_inr
import Theorems.hex_d4.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_expS_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] GlobalTheory.FormalInv.substAlgEquiv_apply
attribute [local simp] GlobalTheory.FormalInv.substAlgEquiv_symm_apply
attribute [local simp] GlobalTheory.FormalInv.sumFamily_inl
attribute [local simp] GlobalTheory.FormalInv.sumFamily_inr



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.TB (dLin transF IsInvPair dAct)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ChartCmp
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory GlobalTheory.ChartVal
variable {k : Type} [CommRing k] {d : ℕ}
namespace GlobalTheory.ChartVal
theorem _root_.solution [Algebra ℚ k] {n : ℕ} {J : Type} (s : Finset J) (f : J → PS k n d)
    (hf : ∀ i, MvPowerSeries.constantCoeff (f i) = 0) : FB.expS k (∑ i ∈ s, f i) = ∏ i ∈ s, FB.expS k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expS_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, gt_expS_add _ _ (hf a) (by simp [map_sum, hf]), ih]
end GlobalTheory.ChartVal
