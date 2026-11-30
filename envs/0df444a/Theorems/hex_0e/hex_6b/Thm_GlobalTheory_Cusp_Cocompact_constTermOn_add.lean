-- Prove2me | Theorems.hex_0e.hex_6b.Thm_GlobalTheory_Cusp_Cocompact_constTermOn_add
-- name    : GlobalTheory.Cusp.Cocompact.constTermOn_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:27:08.465698+00:00
-- url     : https://prove2.me/theorems/0e6bd141-31c9-538b-9453-386ecd1dc1df
-- title:
--   Cocompact: const Term On add
-- statement:
--   The Cocompact construction uses the const Term On add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ConstTermOnMulLeftOfNormalizer.lean#L127-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ConstTermOnMulLeftOfNormalizer.lean#L127-L129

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
open GlobalTheory.Cusp.Cocompact
variable (hc : Cocompact Γ N)
include hc

theorem GlobalTheory.Cusp.Cocompact.constTermOn_add (hφ : LeftInv Γ φ) (hφc : Continuous φ) (hψ : LeftInv Γ ψ) (hψc : Continuous ψ) (x : G) :
    constTermOn Γ N (φ + ψ) x = constTermOn Γ N φ x + constTermOn Γ N ψ x := by sorry
