-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelberg.Unfolded.locConst_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:58.94448+00:00
-- url     : https://prove2.me/submissions/b67366cb-fae2-40df-b2e8-dc5e8584ab31

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_b8.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergEulerProduct
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg GlobalTheory.CompanionTheory.RankinSelberg.Unfolded
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RankinSelberg.Unfolded
theorem _root_.solution (hL : Loc2) (hA : A10) {ψ : ∀ v : Pl, AddChar (Qv v) Circle} (v : Pl) (hψ : IsStd (ψ v))
    (m : Measure (integralGL (Qv v) 2)) [m.IsHaarMeasure] [IsProbabilityMeasure m]
    {μ₁ μ₂ c : (Qv v)ˣ →* ℂˣ} (h₁ : IsUnit1 μ₁) (h₂ : IsUnit1 μ₂) (hc : IsUnit1 c)
    {φ₀ Ψ : (Fin 2 → Qv v) → ℂ} (hφ₀ : SB φ₀) (hΨ : SB Ψ) (x : Qv v) {s : ℂ} (hs : 0 < s.re) :
    IsLocallyConstant (fun g => GodementSectionLocal.localSection c c⁻¹ s Ψ g *
      Av (W2 (ψ v) μ₁ μ₂ φ₀) (fun g => W2 (ψ v) μ₁ μ₂ φ₀ (g * uni2 x)) c s g) := by
  have hW : W2 (ψ v) μ₁ μ₂ φ₀ ∈ V2 (ψ v) μ₁ μ₂ := Submodule.subset_span ⟨φ₀, hφ₀, rfl⟩
  have hW' := (hL (Qv v) (ψ v) hψ μ₁ μ₂ h₁ h₂).1.stable _ hW (uni2 x)
  have h := hA (Qv v) (ψ v) hψ m μ₁ μ₂ c h₁ h₂ hc _ hW _ hW'
  exact ((h.2 Ψ hΨ).1 s hs).mul ((h.1 s hs).2)
end GlobalTheory.CompanionTheory.RankinSelberg.Unfolded
