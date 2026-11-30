-- Prove2me | Theorems.hex_3b.hex_b3.Thm_GlobalTheory_Cusp_leftInv_integrand
-- name    : GlobalTheory.Cusp.leftInv_integrand
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:27:00.966346+00:00
-- url     : https://prove2.me/theorems/3bb39f1c-abef-50d3-99dd-3a49599fce7a
-- title:
--   Cusp: left Inv integrand
-- statement:
--   The Cusp construction uses the left Inv integrand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ConstTermOnMulLeftOfNormalizer.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ConstTermOnMulLeftOfNormalizer.lean#L37-L38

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
omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [DiscreteTopology Γ] [LocallyCompactSpace N]

theorem GlobalTheory.Cusp.leftInv_integrand (hφ : LeftInv Γ φ) (x : G) : LeftInv (Γ.subgroupOf N) fun n : N => φ (n * x) := by sorry
