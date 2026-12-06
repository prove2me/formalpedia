-- Prove2me | solution 1 for GlobalTheory.DualSwap.swap_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:46:31.972602+00:00
-- url     : https://prove2.me/submissions/f0e0a3b8-4535-41bd-94d2-7bbbaf254980

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_fa.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualGOfGQ
import Definitions.hex_bf.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionInvariantRationalTargetStatement
import Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionAutomorphySourceGroup
import Theorems.hex_15.hex_97.Thm_GlobalTheory_DualSwap_continuous_tr
import Theorems.hex_52.hex_f2.Thm_GlobalTheory_DualSwap_theta_trF
import Theorems.hex_13.hex_e4.Thm_P2M_GlobalTheory_DualSwap_theta_trF__0648167e3b52
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_30.hex_34.Thm_GlobalTheory_DualSwap_continuous_dualG
import Theorems.hex_b0.hex_c5.Thm_GlobalTheory_FinWeilO_IsLatRep_cont
import Theorems.hex_1f.hex_c7.Thm_GlobalTheory_FinWeilO_IsLatRep_unit
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_3f.hex_a8.Thm_GlobalTheory_UpqTopology_left_inv
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DualSwap
variable {D : D7}
variable (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
  (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT)
namespace GlobalTheory.DualSwap
theorem _root_.solution {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} (h : IsUnitaryOnTheta ψ S T om) :
    IsUnitaryOnTheta ψ (dualSp T ΛT hT) (dualSp S ΛS hS) (swapOm S T ΛS ΛT hS hT om) where
  pres p f hf := theta_trF' ψ S T ΛS ΛT hS hT (h.pres _ _ (theta_trF ψ S T ΛS ΛT hS hT hf))
  cont f hf w := (h.cont _ (theta_trF ψ S T ΛS ΛT hS hT hf) wᵀ).comp
    (((continuous_dualG S ΛS hS).comp continuous_snd).prodMk ((continuous_dualG T ΛT hT).comp continuous_fst))
  unit μ 𝓕 hμ h𝓕 p f hf := by
    have : IsTopologicalRing (AE D) := IsModuleTopology.isTopologicalRing (AF D.host.F) (AE D)
    have : IsTopologicalAddGroup (AE D) := IsTopologicalRing.to_topologicalAddGroup
    have : IsTopologicalAddGroup (WO S T) := Pi.topologicalAddGroup
    have : IsTopologicalAddGroup (WO (dualSp T ΛT hT) (dualSp S ΛS hS)) := Pi.topologicalAddGroup
    have : BorelSpace (WO S T) := ⟨rfl⟩
    have : BorelSpace (WO (dualSp T ΛT hT) (dualSp S ΛS hS)) := ⟨rfl⟩
    let e : WO (dualSp T ΛT hT) (dualSp S ΛS hS) ≃ₜ+ WO S T :=
      { toFun := fun x => xᵀ, invFun := fun x => xᵀ, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl, continuous_toFun := continuous_tr, continuous_invFun := continuous_tr }
    let m : WO (dualSp T ΛT hT) (dualSp S ΛS hS) ≃ᵐ WO S T := e.toHomeomorph.toMeasurableEquiv
    have hH : (μ.map m).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
    have hp : MeasurePreserving m.symm (μ.map m) μ := (m.measurable.measurePreserving μ).symm m
    have hF : IsAddFundamentalDomain (ratL T S) (m.symm ⁻¹' 𝓕) (μ.map m) := by
      refine h𝓕.preimage_of_equiv hp.quasiMeasurePreserving
        (e := fun γ => (⟨γ.1ᵀ, by obtain ⟨γ, δ, rfl⟩ := γ; exact ⟨δᵀ, rfl⟩⟩ : ratL T S)) ?_ fun γ x => rfl
      constructor
      · intro a b hab
        exact Subtype.ext (congrArg Matrix.transpose (congrArg Subtype.val hab))
      · rintro ⟨_, δ, rfl⟩
        exact ⟨⟨_, δᵀ, rfl⟩, rfl⟩
    have key := h.unit (μ.map m) _ hH hF (dualG S ΛS hS p.2, dualG T ΛT hT p.1) _ (theta_trF ψ S T ΛS ΛT hS hT hf)
    have e1 := hp.setLIntegral_comp_preimage_emb m.symm.measurableEmbedding
      (fun w => ‖swapOm S T ΛS ΛT hS hT om p f w‖ₑ ^ 2) 𝓕
    have e2 := hp.setLIntegral_comp_preimage_emb m.symm.measurableEmbedding (fun w => ‖f w‖ₑ ^ 2) 𝓕
    exact e1.symm.trans (key.trans e2)
end GlobalTheory.DualSwap
