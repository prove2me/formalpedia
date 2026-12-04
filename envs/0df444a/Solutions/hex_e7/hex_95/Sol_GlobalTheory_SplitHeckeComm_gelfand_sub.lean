-- Prove2me | solution 1 for GlobalTheory.SplitHeckeComm.gelfand_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:59:53.330468+00:00
-- url     : https://prove2.me/submissions/1ea550a7-46e5-40e0-a676-3e20fba3f2fc

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_c5.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleCosetOperatorsCommOfAntiInvolution
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
import Definitions.hex_32.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegerUnitSplitPlaceConjugatePrime
import Definitions.hex_3d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmFieldAdeleSplitPlaceSupportIntegral
import Definitions.hex_0e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceDoubleCosetOperatorsCommuteSpherical
import Theorems.hex_33.hex_99.Thm_GlobalTheory_SplitHeckeComm_gelfand
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
open GlobalTheory GlobalTheory.SplitHeckeComm
namespace GlobalTheory.SplitHeckeComm
theorem _root_.solution {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G W) (H U : Subgroup G)
    (τ : G → G) (hmul : ∀ a b, τ (a * b) = τ b * τ a) (hinv : ∀ a, τ (τ a) = a) (hH : ∀ k ∈ H, τ k ∈ H)
    (hU : ∀ k ∈ U, τ k ∈ U)
    (hdc : ∀ g ∈ H, ∃ k₁ ∈ U, ∃ k₂ ∈ U, k₁ ∈ H ∧ k₂ ∈ H ∧ τ g = k₁ * g * k₂) (α β : G) (R S : Finset G)
    (hα : α ∈ H) (hβ : β ∈ H)
    (hR' : ∀ x : G, (∃ k₁ ∈ U, ∃ k₂ ∈ U, k₁ ∈ H ∧ k₂ ∈ H ∧ x = k₁ * α * k₂) → ∃! γ, γ ∈ R ∧ γ⁻¹ * x ∈ U)
    (hR : ∀ γ ∈ R, ∃ k₁ ∈ U, ∃ k₂ ∈ U, k₁ ∈ H ∧ k₂ ∈ H ∧ γ = k₁ * α * k₂)
    (hS' : ∀ x : G, (∃ k₁ ∈ U, ∃ k₂ ∈ U, k₁ ∈ H ∧ k₂ ∈ H ∧ x = k₁ * β * k₂) → ∃! γ, γ ∈ S ∧ γ⁻¹ * x ∈ U)
    (hS : ∀ γ ∈ S, ∃ k₁ ∈ U, ∃ k₂ ∈ U, k₁ ∈ H ∧ k₂ ∈ H ∧ γ = k₁ * β * k₂)
    (x : W) (hx : ∀ k ∈ U, k ∈ H → ρ k x = x) :
    ∑ γ ∈ R, ρ γ (∑ δ ∈ S, ρ δ x) = ∑ δ ∈ S, ρ δ (∑ γ ∈ R, ρ γ x) := by
  classical
  have hmem : ∀ (a : G) (A : Finset G), a ∈ H →
      (∀ γ ∈ A, ∃ k₁ ∈ U, ∃ k₂ ∈ U, k₁ ∈ H ∧ k₂ ∈ H ∧ γ = k₁ * a * k₂) → ∀ γ ∈ A, γ ∈ H := by
    intro a A ha h γ hγ
    obtain ⟨k₁, -, k₂, -, h₁, h₂, rfl⟩ := h γ hγ
    exact H.mul_mem (H.mul_mem h₁ ha) h₂
  have hsum : ∀ A : Finset G, (∀ γ ∈ A, γ ∈ H) → ∀ y : W,
      ∑ γ ∈ A, ρ γ y = ∑ γ ∈ A.subtype (· ∈ H), ρ (γ : G) y := fun A hA y =>
    (Finset.sum_subtype_of_mem (fun γ => ρ γ y) hA).symm
  have h1 : ∀ (a : G) (ha : a ∈ H) (A : Finset G),
      (∀ γ ∈ A, ∃ k₁ ∈ U, ∃ k₂ ∈ U, k₁ ∈ H ∧ k₂ ∈ H ∧ γ = k₁ * a * k₂) →
      ∀ γ ∈ (A.subtype (· ∈ H) : Finset H), ∃ k₁ ∈ U.subgroupOf H, ∃ k₂ ∈ U.subgroupOf H, γ = k₁ * ⟨a, ha⟩ * k₂ := by
    intro a ha A h γ hγ
    obtain ⟨k₁, u₁, k₂, u₂, h₁, h₂, e⟩ := h γ (Finset.mem_subtype.1 hγ)
    exact ⟨⟨k₁, h₁⟩, u₁, ⟨k₂, h₂⟩, u₂, Subtype.ext e⟩
  have h2 : ∀ (a : G) (ha : a ∈ H) (A : Finset G), (∀ γ ∈ A, γ ∈ H) →
      (∀ x : G, (∃ k₁ ∈ U, ∃ k₂ ∈ U, k₁ ∈ H ∧ k₂ ∈ H ∧ x = k₁ * a * k₂) → ∃! γ, γ ∈ A ∧ γ⁻¹ * x ∈ U) →
      ∀ x : H, (∃ k₁ ∈ U.subgroupOf H, ∃ k₂ ∈ U.subgroupOf H, x = k₁ * ⟨a, ha⟩ * k₂) →
        ∃! γ, γ ∈ (A.subtype (· ∈ H) : Finset H) ∧ γ⁻¹ * x ∈ U.subgroupOf H := by
    rintro a ha A hA h x ⟨k₁, u₁, k₂, u₂, e⟩
    obtain ⟨γ, ⟨hγ, hu⟩, huniq⟩ := h x ⟨k₁, u₁, k₂, u₂, k₁.2, k₂.2, congrArg Subtype.val e⟩
    refine ⟨⟨γ, hA γ hγ⟩, ⟨Finset.mem_subtype.2 hγ, hu⟩, fun δ hδ => Subtype.ext ?_⟩
    exact huniq δ ⟨Finset.mem_subtype.1 hδ.1, hδ.2⟩
  have hRH := hmem α R hα hR
  have hSH := hmem β S hβ hS
  rw [hsum R hRH, hsum S hSH x, hsum S hSH, hsum R hRH x]
  refine gelfand (ρ.comp H.subtype) (U.subgroupOf H) (fun g => ⟨τ g, hH g g.2⟩)
    (fun a b => Subtype.ext (hmul a b)) (fun a => Subtype.ext (hinv a)) (fun g => ?_) (fun k hk => hU k hk)
    ⟨α, hα⟩ ⟨β, hβ⟩ _ _ (h1 α hα R hR) (h2 α hα R hRH hR') (h1 β hβ S hS) (h2 β hβ S hSH hS') x
    (fun k hk => hx k hk k.2)
  obtain ⟨k₁, u₁, k₂, u₂, h₁, h₂, e⟩ := hdc g g.2
  exact ⟨⟨k₁, h₁⟩, u₁, ⟨k₂, h₂⟩, u₂, Subtype.ext e⟩
end GlobalTheory.SplitHeckeComm
