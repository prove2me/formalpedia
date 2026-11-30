-- Prove2me | Theorems.hex_3f.hex_01.Thm_GlobalTheory_T_fundamental_domain_independent_integral
-- name    : GlobalTheory.T.fundamental_domain_independent_integral
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:25:42.756058+00:00
-- url     : https://prove2.me/theorems/3f017b47-5a8f-5931-8c83-2f48888a7aca
-- title:
--   T: fundamental domain independent integral
-- statement:
--   The T construction uses the fundamental domain independent integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainIndependentIntegralStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainIndependentIntegralStatement.lean#L7-L8

import Mathlib
import Definitions.hex_12.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIndependentIntegral
import Mathlib
import Definitions.hex_5d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIndependentIntegralStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fundamental_domain_independent_integral : ∀ {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant] (H : Subgroup G) (ν : Measure H) [SFinite ν], MeasurePreserving (fun p : H => p⁻¹) ν ν → ∀ 𝓓₁ 𝓓₂ : Set G, NullMeasurableSet 𝓓₁ μ → NullMeasurableSet 𝓓₂ μ → ∀ c₁ c₂ : ENNReal, (∀ᵐ g ∂μ, ν {p : H | (p : G) * g ∈ 𝓓₁} = c₁) → (∀ᵐ g ∂μ, ν {p : H | (p : G) * g ∈ 𝓓₂} = c₂) → ∀ φ : G → ENNReal, AEMeasurable φ μ → (∀ p ∈ H, ∀ g, φ (p * g) = φ g) → c₂ * ∫⁻ g in 𝓓₁, φ g ∂μ = c₁ * ∫⁻ g in 𝓓₂, φ g ∂μ := by sorry
