-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LocFn.exists_coeff_regular_of_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:35:33.164626+00:00
-- url     : https://prove2.me/submissions/6e236e2d-d2f9-42cf-bcfb-983910117720

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEig
import Definitions.hex_d3.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeEqSpanOfIsFrameAt
import Definitions.hex_7d.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExteriorCoeffRatioRegular
import Theorems.hex_45.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_iotaMulti_ne_zero_of_linearIndependent
import Theorems.hex_b7.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_exists_unit_of_span_eq
import Theorems.hex_6d.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_Lat_wedge_eq_span_of_isFrameAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.LocFn
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFn
namespace GlobalTheory.CompanionTheory.Ar.LocFn
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (V : Type) [AddCommGroup V] [Module Ω V] (A B : Lat ξ V) (p q : ℕ) (a : ⋀[Ω]^p V) (b : ⋀[Ω]^q V) (x : Cpt ξ) (b₁ : Fin p → V) (b₂ : Fin q → V), IsCoeffAt A B p q a b x 1 → A.IsFrameAt b₁ x → B.IsFrameAt b₂ x → ∃ α κ : Ω, a = α • exteriorPower.ιMulti Ω p b₁ ∧ b = κ • exteriorPower.ιMulti Ω q b₂ ∧ α / κ ∈ regAt ξ x := by
  intro X Ω _ ξ V _ _ A B p q a b x b₁ b₂ hc f₁ f₂
  obtain ⟨α₀, β₀, hα, hβ, hA, hB, h1⟩ := hc
  rw [one_mul] at h1
  subst h1
  rw [Lat.wedge_eq_span_of_isFrameAt _ _ _ _ _ _ _ _ f₁] at hA
  rw [Lat.wedge_eq_span_of_isFrameAt _ _ _ _ _ _ _ _ f₂] at hB
  obtain ⟨u, -, hu, -, hau⟩ := exists_unit_of_span_eq (regAt ξ x)
    (iotaMulti_ne_zero_of_linearIndependent f₁.1) hA.symm
  obtain ⟨t, ht0, -, hti, hbt⟩ := exists_unit_of_span_eq (regAt ξ x)
    (iotaMulti_ne_zero_of_linearIndependent f₂.1) hB.symm
  refine ⟨u / α₀, t / α₀, ?_, ?_, ?_⟩
  · rw [div_eq_inv_mul, mul_smul, ← hau, smul_smul, inv_mul_cancel₀ hα, one_smul]
  · rw [div_eq_inv_mul, mul_smul, ← hbt, smul_smul, inv_mul_cancel₀ hα, one_smul]
  · have : u / α₀ / (t / α₀) = u * t⁻¹ := by field_simp
    rw [this]
    exact mul_mem hu hti
end GlobalTheory.CompanionTheory.Ar.LocFn
