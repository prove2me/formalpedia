-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.desc_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:03:23.29082+00:00
-- url     : https://prove2.me/submissions/a31757a9-52b2-4831-9142-512b6bbef7eb

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_47.hex_24.Thm_Formalism_RepresentationBoundsCohomology_N2_lifting_theorem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (O : Type) [CommRing O] [Algebra ℤ_[ℓ] O]
    (H₁ H₂ H₁' H₂' : Type)
    [AddCommGroup H₁] [Module O H₁] [AddCommGroup H₂] [Module O H₂]
    [AddCommGroup H₁'] [Module O H₁'] [AddCommGroup H₂'] [Module O H₂']
    (Hf₁ : Submodule O H₁) (Hf₂ : Submodule O H₂) (Hf₁' : Submodule O H₁') (Hf₂' : Submodule O H₂')
    (h : H₁ →ₗ[O] H₂) (h' : H₁' →ₗ[O] H₂') (res₂ : H₂' →ₗ[O] H₂)
    (cor₁ : H₁ →ₗ[O] H₁') (cor₂ : H₂ →ₗ[O] H₂') (g E : ℕ) (hg : 0 < g)
    (hcr : ∀ x, cor₂ (res₂ x) = (g : O) • x)
    (hnat : ∀ x, h' (cor₁ x) = cor₂ (h x))
    (hres : ∀ x ∈ Hf₂', res₂ x ∈ Hf₂) (hcor : ∀ x ∈ Hf₁, cor₁ x ∈ Hf₁')
    (hE : ∀ κ ∈ Hf₂, ∃ κ₁ ∈ Hf₁, h κ₁ = ((ℓ : O) ^ E) • κ) :
    ∀ κ' ∈ Hf₂', ∃ κ₁' ∈ Hf₁', h' κ₁' = ((ℓ : O) ^ (E + padicValNat ℓ g)) • κ' := by
  let _ : Module ℤ_[ℓ] H₁ := Module.compHom H₁ (algebraMap ℤ_[ℓ] O)
  let _ : Module ℤ_[ℓ] H₂ := Module.compHom H₂ (algebraMap ℤ_[ℓ] O)
  let _ : Module ℤ_[ℓ] H₁' := Module.compHom H₁' (algebraMap ℤ_[ℓ] O)
  let _ : Module ℤ_[ℓ] H₂' := Module.compHom H₂' (algebraMap ℤ_[ℓ] O)
  have _ : IsScalarTower ℤ_[ℓ] O H₁ := ⟨fun a b x => by
    change (a • b) • x = algebraMap ℤ_[ℓ] O a • b • x
    rw [Algebra.smul_def, mul_smul]⟩
  have _ : IsScalarTower ℤ_[ℓ] O H₂ := ⟨fun a b x => by
    change (a • b) • x = algebraMap ℤ_[ℓ] O a • b • x
    rw [Algebra.smul_def, mul_smul]⟩
  have _ : IsScalarTower ℤ_[ℓ] O H₁' := ⟨fun a b x => by
    change (a • b) • x = algebraMap ℤ_[ℓ] O a • b • x
    rw [Algebra.smul_def, mul_smul]⟩
  have _ : IsScalarTower ℤ_[ℓ] O H₂' := ⟨fun a b x => by
    change (a • b) • x = algebraMap ℤ_[ℓ] O a • b • x
    rw [Algebra.smul_def, mul_smul]⟩
  have key := Formalism.RepresentationBoundsCohomology.N2.lifting_theorem.2.2 ℓ H₁ H₂ H₁' H₂'
    (Hf₁.restrictScalars ℤ_[ℓ]) (Hf₂.restrictScalars ℤ_[ℓ]) (Hf₁'.restrictScalars ℤ_[ℓ])
    (Hf₂'.restrictScalars ℤ_[ℓ]) (h.restrictScalars ℤ_[ℓ]) (h'.restrictScalars ℤ_[ℓ])
    (res₂.restrictScalars ℤ_[ℓ]) (cor₁.restrictScalars ℤ_[ℓ]) (cor₂.restrictScalars ℤ_[ℓ]) g E hg
    (fun x => by
      change cor₂ (res₂ x) = algebraMap ℤ_[ℓ] O (g : ℤ_[ℓ]) • x
      rw [map_natCast]; exact hcr x)
    hnat hres hcor
    (fun κ hκ => by
      obtain ⟨κ₁, h1, h2⟩ := hE κ hκ
      refine ⟨κ₁, h1, ?_⟩
      change h κ₁ = algebraMap ℤ_[ℓ] O ((ℓ : ℤ_[ℓ]) ^ E) • κ
      rw [map_pow, map_natCast]; exact h2)
  intro κ' hκ'
  obtain ⟨κ₁', h1, h2⟩ := key κ' hκ'
  refine ⟨κ₁', h1, ?_⟩
  have h3 : h' κ₁' = algebraMap ℤ_[ℓ] O ((ℓ : ℤ_[ℓ]) ^ (E + padicValNat ℓ g)) • κ' := h2
  rw [map_pow, map_natCast] at h3
  exact h3
end Formalism.MainNotions.LiftingTheory
