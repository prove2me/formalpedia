-- Prove2me | Theorems.hex_44.hex_d0.Thm_GlobalTheory_DefLiftHecke_integral_comb
-- name    : GlobalTheory.DefLiftHecke.integral_comb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:37:58.459495+00:00
-- url     : https://prove2.me/theorems/44d0f92f-844d-5fd8-9152-4eed44b4cc66
-- title:
--   Def Lift Hecke: integral comb
-- statement:
--   The Def Lift Hecke construction uses the integral comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaLiftGoodProjectorIntertwinesMatchedHecke.lean#L22-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaLiftGoodProjectorIntertwinesMatchedHecke.lean#L22-L89

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_fd.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaIntegralVacuumIntertwinesSphericalHecke
import Definitions.hex_f7.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelOperatorsAtPrimeOffLevelDatum
import Definitions.hex_51.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FockVectorsChainIsVacuumOffThetaLevelsStatement
import Definitions.hex_30.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegrandIntegrable
import Definitions.hex_8b.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnThetaDefinite
import Definitions.hex_f1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultiplicitySpaceEqZeroOfApplyNonzeroTensorZero
import Definitions.hex_12.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftGoodProjectorIntertwinesMatchedHecke
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace ComplexOrder
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DefLiftHecke

theorem GlobalTheory.DefLiftHecke.integral_comb {G H X M ι κ : Type} [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] {μ : Measure H} [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    {Γ : Subgroup H} [Countable Γ] {𝓕 : Set H} (h𝓕 : IsFundamentalDomain Γ 𝓕 μ) (K : Set H)
    [AddCommGroup X] [Module ℂ X] [AddCommGroup M] [Module ℂ M] (om : H × G →* Module.End ℂ M) (ℓ : M →ₗ[ℂ] ℂ)
    (L : X →ₗ[ℂ] M) (F : H → X) (s : Finset ι) (c : ι → ℂ) (A A' : ι → Finset H) (s' : Finset κ) (c' : κ → ℂ)
    (B : κ → Finset G)
    (hl : ∀ w, ∀ γ ∈ Γ, ∀ h g, ℓ (om (γ * h, g) (L w)) = ℓ (om (h, g) (L w)))
    (hfix : ∀ w, ∀ k ∈ K, om (k, 1) (L w) = L w)
    (hFl : ∀ γ ∈ Γ, ∀ h, F (γ * h) = F h) (hFr : ∀ k ∈ K, ∀ h, F (h * k) = F h)
    (hint : ∀ g y, IntegrableOn (fun h => ℓ (om (h, g) (L (F (h * y))))) 𝓕 μ)
    (hd : ∀ d, ∃ α, ∃ R' : Finset H, R'.card = (A d).card ∧ (∀ a ∈ A d, ∃ k₁ ∈ K, ∃ k₂ ∈ K, a = k₁ * α * k₂) ∧
      (∀ a ∈ R', ∃ k₁ ∈ K, ∃ k₂ ∈ K, a = k₁ * α⁻¹ * k₂) ∧
      ∀ w, ∑ a ∈ R', om (a, 1) (L w) = ∑ a ∈ A' d, om (a, 1) (L w))
    (hM : ∀ w, ∑ d ∈ s, c d • ∑ a ∈ A' d, om (a, 1) (L w) = ∑ d ∈ s', c' d • ∑ b ∈ B d, om (1, b) (L w)) (g : G) :
    ∫ h in 𝓕, ℓ (om (h, g) (L (∑ d ∈ s, c d • ∑ a ∈ A d, F (h * a)))) ∂μ =
      ∑ d ∈ s', c' d * ∑ b ∈ B d, ∫ h in 𝓕, ℓ (om (h, g * b) (L (F h))) ∂μ := by sorry
