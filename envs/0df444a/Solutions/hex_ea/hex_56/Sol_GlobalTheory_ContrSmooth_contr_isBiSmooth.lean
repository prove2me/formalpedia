-- Prove2me | solution 1 for GlobalTheory.ContrSmooth.contr_isBiSmooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T06:39:50.797483+00:00
-- url     : https://prove2.me/submissions/023f4edc-7a30-4cd3-bc10-fb34c771f85d

import Mathlib
import Definitions.hex_d0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymplOHZeroRight
import Definitions.hex_72.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLinkMapAdditiveRationalEquivariant
import Definitions.hex_0e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselLineLinkGramSimilitudeBijective
import Definitions.hex_24.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicMatrixQuotientPeriodicIntegralContinuousPa
import Definitions.hex_4b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfIsTheta
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaContractionIsBiSmooth
import Theorems.hex_12.hex_c8.Thm_GlobalTheory_ContrSmooth_LocSm_mul
import Theorems.hex_02.hex_25.Thm_GlobalTheory_ContrSmooth_LocSm_comp
import Theorems.hex_31.hex_24.Thm_GlobalTheory_ContrSmooth_contDiff_integral
import Theorems.hex_41.hex_b3.Thm_GlobalTheory_ContrSmooth_locSm_theta
import Theorems.hex_9b.hex_29.Thm_GlobalTheory_ContrSmooth_extL_fin
import Theorems.hex_d5.hex_62.Thm_GlobalTheory_ContrSmooth_extR_fin
import Theorems.hex_15.hex_a3.Thm_GlobalTheory_ContrSmooth_integrand_periodic
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_b8.hex_46.Thm_Formalism_IndefR_Bridge_ClassPres_extL_apply
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_91.hex_a0.Thm_GlobalTheory_BesselChar_Unip_mul
import Theorems.hex_a9.hex_e5.Thm_GlobalTheory_ContrComb_continuous_extL
import Theorems.hex_be.hex_1e.Thm_GlobalTheory_ContrComb_continuous_extR
import Theorems.hex_c4.hex_32.Thm_GlobalTheory_ContrComb_extL_apply
import Theorems.hex_ae.hex_55.Thm_GlobalTheory_ContrComb_extR_apply
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_7e.hex_f6.Thm_GlobalTheory_LinkKappa_kappa_props
import Theorems.hex_30.hex_67.Thm_GlobalTheory_MixModel_OrthDec_continuous_resS_symm
import Theorems.hex_52.hex_fa.Thm_GlobalTheory_MixModel_OrthDec_continuous_resT_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_f0.hex_5f.Thm_GlobalTheory_Unf_LinkGram_link_gram
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Matrix
open GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw
open scoped ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ContrSmooth
variable {D : D7}
namespace GlobalTheory.ContrSmooth
theorem _root_.solution : ∀ (D : D7) (ρ σ : ℕ) (B : BesLev D ρ) (B' : BesLev D σ) (l : Link B B'.L B'.ζ) (S : HSp D) (vL : VolM D B'.L.rank S.rank) (ψ : AddChar (AF D.host.F) ℂ) (f₁ : WO B.V₀ S → ℂ) (f₂ : WO S B'.V₀ → ℂ), IsThetaFunO ψ B.V₀ S f₁ → IsThetaFunO ψ S B'.V₀ f₂ → IsBiSmooth (contr l S vL f₁ f₂) := by
  intro D ρ σ B B' l S vL ψ f₁ f₂ h₁ h₂ n L L' hL hL' h0 h0' u v
  have hτ := (GlobalTheory.Unf.LinkGram.link_gram D ρ B B'.L B'.ζ B'.line l).1
  have hκ : Continuous (l.κ S) := (GlobalTheory.LinkKappa.kappa_props D B.L B'.L S l.τ 1 hτ (l.κ S) (fun _ => rfl)).2.1
  have k₁ := (locSm_theta h₁ ((ContrComb.extL B.o).comp L) ((ContrComb.continuous_extL B.o).comp hL)
    fun t => extL_fin B.o _ (h0 t)).comp (φ := fun w : WO S B'.L => (B.o.resS S).symm (u, l.κ S w))
    ((B.o.continuous_resS_symm S).comp (continuous_const.prodMk hκ))
  have k₂ := (locSm_theta h₂ ((ContrComb.extR B'.o).comp L') ((ContrComb.continuous_extR B'.o).comp hL')
    fun t => extR_fin B'.o _ (h0' t)).comp (φ := fun w : WO S B'.L => (B'.o.resT S).symm (v, w))
    ((B'.o.continuous_resT_symm S).comp (continuous_const.prodMk continuous_id))
  have k : LocSm fun (w : WO S B'.L) (t : Fin n → ℝ) =>
      f₂ ((B'.o.resT S).symm (v + L' t, w)) * f₁ ((B.o.resS S).symm (u + L t, l.κ S w)) := by
    convert k₂.mul k₁ using 5 with w t w t
    · rw [AddMonoidHom.comp_apply, ContrComb.extR_apply, ← map_add, Prod.mk_add_mk, add_zero]
    · rw [AddMonoidHom.comp_apply, ContrComb.extL_apply, ← map_add, Prod.mk_add_mk, add_zero]
  exact contDiff_integral vL k fun γ hγ w t => integrand_periodic l S h₁ h₂ _ _ γ hγ w
end GlobalTheory.ContrSmooth
