-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.WeightInverseContinuity.ddW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:55:30.537512+00:00
-- url     : https://prove2.me/submissions/686b21dc-1997-493a-93a6-38d086d03fea

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_2f.hex_be.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_WeightInverseContinuity
import Theorems.hex_4a.hex_6c.Thm_PositivityTheory_AdelicQuotientData_WeightInverseContinuity_norm_mulL
import Theorems.hex_c4.hex_14.Thm_PositivityTheory_AdelicQuotientData_WeightInverseContinuity_fderiv_chart
import Theorems.hex_ef.hex_b8.Thm_PositivityTheory_AdelicQuotientData_WeightInverseContinuity_chart_sub_lieD
import Theorems.hex_f8.hex_03.Thm_PositivityTheory_AdelicQuotientData_WeightInverseContinuity_lipW
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.WeightInverseContinuity
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]
namespace PositivityTheory.AdelicQuotientData.WeightInverseContinuity
theorem _root_.solution {f : GA E a → ℂ} (hf : f ∈ Sm E a) {K K2 Q r : ℝ} (hK : 0 ≤ K) (hK2 : 0 ≤ K2) (g : GA E a)
    (hr : Metric.ball (oneL E a) r ⊆ invSet E a) (hQ : ∀ x ∈ Metric.ball (oneL E a) r, ‖invL x‖ ≤ Q)
    (hb1 : ∀ Z, ∀ x ∈ Metric.ball (oneL E a) r, ‖chart (lieD Z f) g x‖ ≤ K * ‖Z‖)
    (hb2 : ∀ Y Z, ∀ x ∈ Metric.ball (oneL E a) r, ‖chart (lieD Z (lieD Y f)) g x‖ ≤ K2 * ‖Y‖ * ‖Z‖)
    {x : Lie E a} (hx : x ∈ Metric.ball (oneL E a) r) :
    ‖fderiv ℝ (chart f g) x - fderiv ℝ (chart f g) (oneL E a)‖ ≤
      K * a * ‖invL x - oneL E a‖ + K2 * a * Q * ‖x - oneL E a‖ := by
  have hQ0 : 0 ≤ Q := (norm_nonneg _).trans (hQ x hx)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Y => ?_
  rw [ContinuousLinearMap.sub_apply, fderiv_chart hf g (hr hx)]
  have e1 : fderiv ℝ (chart f g) (oneL E a) Y = lieD Y f g := rfl
  have e2 : chart (lieD (toL ((Matrix.of x)⁻¹ * Matrix.of Y)) f) g x - chart (lieD Y f) g x =
      chart (lieD (toL (Matrix.of (invL x - oneL E a) * Matrix.of Y)) f) g x := by
    rw [chart_sub_lieD _ _ _ g (hr hx)]
    congr 2
    show (toL ((Matrix.of x)⁻¹ * Matrix.of Y) : Lie E a) - toL (Matrix.of Y) =
      toL (((Matrix.of x)⁻¹ - 1) * Matrix.of Y)
    rw [Matrix.sub_mul, Matrix.one_mul]
    rfl
  have hl := lipW (lieD_mem_Sm Y hf) (by positivity : 0 ≤ K2 * ‖Y‖) g hr hQ (fun Z z hz => hb2 Y Z z hz) hx
  rw [e1, show chart (lieD (toL ((Matrix.of x)⁻¹ * Matrix.of Y)) f) g x - lieD Y f g =
    (chart (lieD (toL ((Matrix.of x)⁻¹ * Matrix.of Y)) f) g x - chart (lieD Y f) g x) +
      (chart (lieD Y f) g x - lieD Y f g) by ring, e2]
  calc _ ≤ ‖chart (lieD (toL (Matrix.of (invL x - oneL E a) * Matrix.of Y)) f) g x‖ +
        ‖chart (lieD Y f) g x - lieD Y f g‖ := norm_add_le _ _
    _ ≤ K * (a * ‖invL x - oneL E a‖ * ‖Y‖) + K2 * ‖Y‖ * (a * Q) * ‖x - oneL E a‖ :=
        add_le_add ((hb1 _ x hx).trans (mul_le_mul_of_nonneg_left (norm_mulL _ _) hK)) hl
    _ = _ := by ring
end PositivityTheory.AdelicQuotientData.WeightInverseContinuity
