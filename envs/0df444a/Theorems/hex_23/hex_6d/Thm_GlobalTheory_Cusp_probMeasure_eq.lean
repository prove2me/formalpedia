-- Prove2me | Theorems.hex_23.hex_6d.Thm_GlobalTheory_Cusp_probMeasure_eq
-- name    : GlobalTheory.Cusp.probMeasure_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:27:15.82514+00:00
-- url     : https://prove2.me/theorems/236d96ff-4463-5afb-9afe-decab927bfa7
-- title:
--   Cusp: prob Measure eq
-- statement:
--   The Cusp construction uses the prob Measure eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ConstTermOnMulLeftOfNormalizer.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ConstTermOnMulLeftOfNormalizer.lean#L40-L47

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegrableOnFundamentalDomainOfCocompact
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Cusp
variable {G : Type} [Group G] [TopologicalSpace G] (Γ N : Subgroup G)
variable [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [DiscreteTopology Γ]
  [LocallyCompactSpace N]
variable {Γ N} {φ ψ : G → ℂ} {μ : Measure N} {𝓕 : Set N}

theorem GlobalTheory.Cusp.probMeasure_eq (μ : Measure N) [μ.IsHaarMeasure] :
    probMeasure Γ N = (quotMeasure (Γ.subgroupOf N) μ univ)⁻¹ • quotMeasure (Γ.subgroupOf N) μ := by sorry
