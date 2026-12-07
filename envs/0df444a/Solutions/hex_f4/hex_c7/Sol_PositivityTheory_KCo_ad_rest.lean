-- Prove2me | solution 1 for PositivityTheory.KCo.ad_rest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:33:40.424329+00:00
-- url     : https://prove2.me/submissions/c22b8444-22d2-4adc-9cea-36acc60412be

import Definitions.hex_f5.hex_e8.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictDef
import Definitions.hex_ca.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ActEEqOfConjRelated
import Definitions.hex_79.hex_ab.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_HermitianCharacters_SelfDualLatticeFiltrationCharacter
import Definitions.hex_4c.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_WeilRepresentationThetaEquivariance
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_ec.hex_d0.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictAd
import Theorems.hex_f4.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_SvN_indep_of
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_b0.hex_c7.Thm_PositivityTheory_Member_ZakTransform_lift_mem
import Theorems.hex_35.hex_ac.Thm_PositivityTheory_Member_ZakTransform_lift_tens


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KCo
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open PositivityTheory.Member.ZakTransform GlobalTheory.CompanionTheory.Ar.SvN GlobalTheory.EmbChart
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {v : Pl F}
namespace PositivityTheory.KCo
theorem _root_.solution (r : (κ → AF F) → ℂ) (φ₀ : (κ → Fv F v) → ℂ) (hne : φ₀ ≠ 0) (hr : Rest (evFin F v) φ₀ r)
    (φ : (κ → Fv F v) → ℂ) (hφ : φ ∈ SB (κ → Fv F v)) : Rest (evFin F v) φ r := by
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hne
  let S : Module.End ℂ ((κ → Fv F v) → ℂ) := (LinearMap.proj y : ((κ → Fv F v) → ℂ) →ₗ[ℂ] ℂ).smulRight ((φ₀ y)⁻¹ • φ)
  have h := lift_mem (v := v) (S := S) (fun θ _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hφ)) hr.2
  rw [lift_tens _ _ (indep_of hr.1)] at h
  have e : S φ₀ = φ := by
    change φ₀ y • (φ₀ y)⁻¹ • φ = φ
    rw [smul_smul, mul_inv_cancel₀ hy, one_smul]
  exact ⟨hr.1, e ▸ h⟩
end PositivityTheory.KCo
