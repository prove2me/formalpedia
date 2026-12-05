-- Prove2me | Theorems.hex_2d.hex_8f.Thm_GlobalTheory_T_classTerm_converges_of_lintegral_unfolding_eq
-- name    : GlobalTheory.T.classTerm_converges_of_lintegral_unfolding_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:24:47.533504+00:00
-- url     : https://prove2.me/theorems/2d8fcdec-ce34-5796-afe4-496eb75350d6
-- title:
--   T: class Term converges of lintegral unfolding eq
-- statement:
--   The T construction uses the class Term converges of lintegral unfolding eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ClassTermConvergesOfLintegralUnfoldingEqStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ClassTermConvergesOfLintegralUnfoldingEqStatement.lean#L8-L9

import Mathlib
import Definitions.hex_f9.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClassTermConvergesOfLintegralUnfoldingEq
import Mathlib
import Definitions.hex_9c.hex_fc.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_NonFieldTypeVanishing
import Definitions.hex_fd.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClassTermConvergesOfLintegralUnfoldingEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.classTerm_converges_of_lintegral_unfolding_eq : ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H] [LocallyCompactSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H] (Γ : Subgroup H) [DiscreteTopology Γ] (γ : H), γ ∈ Γ → ∀ (μ : Measure H) (𝓕 : Set H) (ν : Measure (Quot (cent γ))) (a : ℝ≥0∞), a < ⊤ → (∀ G : H → ℝ≥0∞, Measurable G → ∫⁻ x in 𝓕, ∑' δ : GlobalTheory.IndefiniteRowSideFullHecke.NonFieldTypeVanishingAlt.ratClass Γ γ, G (x⁻¹ * δ * x) ∂μ = a * ∫⁻ q, G (q.out⁻¹ * γ * q.out) ∂ν) → ∀ (f : H → ℂ) (c : ℂ), Continuous f → HasCompactSupport f → Integrable (fun q : Quot (cent γ) => f (q.out⁻¹ * γ * q.out)) ν → ∫ q, f (q.out⁻¹ * γ * q.out) ∂ν = c → GlobalTheory.IndefiniteRowSideFullHecke.NonFieldTypeVanishingAlt.HasClassInt Γ μ 𝓕 γ f (a.toReal * c) := by sorry
