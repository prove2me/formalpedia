-- Prove2me | solution 1 for GlobalTheory.ReadingNorm.integral_phiC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:05:28.318479+00:00
-- url     : https://prove2.me/submissions/df290e79-9c07-4f75-9cfd-4de1459c7bcb

import Mathlib
import Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JEvExists
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_19.hex_17.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecCond
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_c7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_VolPairExAndFinVol
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_c9.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIntegralMulRight
import Definitions.hex_92.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuotMeasureEqSmul
import Theorems.hex_0b.hex_06.Thm_GlobalTheory_ReadingNorm_integral_star_mul
import Theorems.hex_80.hex_95.Thm_GlobalTheory_ReadingNorm_norm_phiJ
import Theorems.hex_7b.hex_64.Thm_GlobalTheory_ReadingNorm_jFn_apply
import Theorems.hex_e2.hex_12.Thm_Formalism_L2_PjFree_goodEmb_goodOf
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_76.hex_d6.Thm_Formalism_L2_Pj_dom_wtA
import Theorems.hex_f3.hex_93.Thm_Formalism_L2_Pj_goodEmb_goodOf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.FWT ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RealGeo
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ReadingNorm
variable {D : D7}
namespace GlobalTheory.ReadingNorm
theorem _root_.solution (T : CoreJ D) (hL : LawsJ T) (h : LawsCore T.toCore) {j : ℕ} (hj : InR D j) (w : WeightFamilies.Wt D j)
    {σ σ' : T.Q.c.F →+* ℂ} (hσ : σ = goodOf T.Q.c σ') {W : HSp D} (hV : T.V j σ = W) (hs : W.SigOK)
    {ν : Measure (GA D W)} {𝓕 : Set (GA D W)} (hν : ν.IsHaarMeasure) (h𝓕 : IsFundamentalDomain (GQ W) 𝓕 ν)
    (f : T.cuspA j (wtA w) w.n) (hφ : ∀ γ ∈ GQ W, ∀ g, phiC T hV (wtA w) (f : T.R j) (γ * g) = phiC T hV (wtA w) (f : T.R j) g) :
    ∫ g in 𝓕, star (phiC T hV (wtA w) (f : T.R j) g) * phiC T hV (wtA w) (f : T.R j) g ∂ν =
      (((ν 𝓕).toReal * h.Nl j w σ' (f : T.R j) ^ 2 : ℝ) : ℂ) := by
  have hg : GoodEmb T.Q.c σ := hσ ▸ goodEmb_goodOf _ σ'
  have hm := h.cuspidalL2Subspace j hj σ hg _ _ (dom_wtA w)
  have e : h.Nl j w σ' (f : T.R j) = lieFac (T.Q.Dw j) (xiR D) (wtA w) * ‖(hm f).toLp _‖ := by
    subst hσ
    rw [LawsCore.Nl, dif_pos hj, l2C, dif_pos f.2]
    rfl
  rw [e]
  clear e hσ
  subst hV
  have e2 : phiC T rfl (wtA w) (f : T.R j) = T.phiJ j σ (wtA w) (f : T.R j) := rfl
  rw [e2] at hφ ⊢
  exact integral_star_mul (T.V j σ) hs hν h𝓕 _ hφ _ (hm f) _ fun q =>
    (norm_phiJ T hL hj w hg f q.out).trans (congrArg (_ * ‖·‖) (jFn_apply T w σ f q).symm)
end GlobalTheory.ReadingNorm
