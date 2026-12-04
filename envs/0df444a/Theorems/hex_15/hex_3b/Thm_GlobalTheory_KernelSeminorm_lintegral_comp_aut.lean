-- Prove2me | Theorems.hex_15.hex_3b.Thm_GlobalTheory_KernelSeminorm_lintegral_comp_aut
-- name    : GlobalTheory.KernelSeminorm.lintegral_comp_aut
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:33:44.509634+00:00
-- url     : https://prove2.me/theorems/153b98bb-9654-553c-b942-e393371726bb
-- title:
--   Kernel Seminorm: lintegral comp aut
-- statement:
--   The Kernel Seminorm construction uses the lintegral comp aut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaGrowthOfThetaSquareIntegrable.lean#L35-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaGrowthOfThetaSquareIntegrable.lean#L35-L57

import Mathlib
import Definitions.hex_03.hex_8a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaKernelGrowth
import Definitions.hex_97.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HermitianSymplecticScalars
import Definitions.hex_5c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralCompactLe
import Definitions.hex_74.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsModGrowthExpLeNormInfPow
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_b2.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaGrowthOfThetaSquareIntegrable
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open scoped Topology Pointwise ENNReal NNReal TensorProduct
open GlobalTheory GlobalTheory.KernelSeminorm

theorem GlobalTheory.KernelSeminorm.lintegral_comp_aut {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (Γ : AddSubgroup G) [DiscreteTopology Γ] {K : Set G} (hK : IsCompact K) (hc : ∀ x : G, ∃ γ ∈ Γ, γ + x ∈ K)
    (e : G ≃ₜ+ G) (he : ∀ x, e x ∈ Γ ↔ x ∈ Γ) {μ μ' : Measure G} {𝓕 𝓕' : Set G} (h : μ.IsAddHaarMeasure)
    (h𝓕 : IsAddFundamentalDomain Γ 𝓕 μ) (h1 : μ 𝓕 = 1) (h' : μ'.IsAddHaarMeasure)
    (h𝓕' : IsAddFundamentalDomain Γ 𝓕' μ') (h1' : μ' 𝓕' = 1) {f : G → ℂ} (hf : Continuous f)
    (hp : ∀ γ ∈ Γ, ∀ w, ‖f (γ + w)‖ = ‖f w‖) : ∫⁻ w in 𝓕, ‖f (e w)‖ₑ ^ 2 ∂μ = ∫⁻ w in 𝓕', ‖f w‖ₑ ^ 2 ∂μ' := by sorry
