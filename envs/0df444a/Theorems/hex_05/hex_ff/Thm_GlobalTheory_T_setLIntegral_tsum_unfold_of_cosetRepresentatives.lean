-- Prove2me | Theorems.hex_05.hex_ff.Thm_GlobalTheory_T_setLIntegral_tsum_unfold_of_cosetRepresentatives
-- name    : GlobalTheory.T.setLIntegral_tsum_unfold_of_cosetRepresentatives
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T06:10:53.320862+00:00
-- url     : https://prove2.me/theorems/05ff41eb-5e6f-539b-8367-ac9b9fbbe5cc
-- title:
--   T: set LIntegral tsum unfold of coset Representatives
-- statement:
--   The T construction uses the set LIntegral tsum unfold of coset Representatives property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SetLIntegralTsumUnfoldOfCosetRepresentativesStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SetLIntegralTsumUnfoldOfCosetRepresentativesStatement.lean#L8-L9

import Mathlib
import Definitions.hex_38.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetLIntegralTsumUnfoldOfCosetRepresentatives
import Mathlib
import Definitions.hex_a9.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactSpaceAxis
import Definitions.hex_08.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetLIntegralTsumUnfoldOfCosetRepresentativesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory.ResLine
open scoped ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.setLIntegral_tsum_unfold_of_cosetRepresentatives : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) (Γ Λ : Subgroup G) [Countable Γ] (T : Set Γ) (𝓕 D : Set G), μ.IsHaarMeasure → Λ ≤ Γ → (∀ γ : Γ, ∃! t, t ∈ T ∧ ((γ * t⁻¹ : Γ) : G) ∈ Λ) → IsFundamentalDomain Γ 𝓕 μ → IsFundamentalDomain Λ D μ → ∀ f : G → ℝ≥0∞, Measurable f → (∀ γ ∈ Λ, ∀ g, f (γ * g) = f g) → ∫⁻ g in 𝓕, ∑' t : T, f (t.1.1 * g) ∂μ = ∫⁻ g in D, f g ∂μ := by sorry
