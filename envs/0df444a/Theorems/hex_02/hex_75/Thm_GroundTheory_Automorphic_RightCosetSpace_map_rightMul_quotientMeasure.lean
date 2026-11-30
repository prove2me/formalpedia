-- Prove2me | Theorems.hex_02.hex_75.Thm_GroundTheory_Automorphic_RightCosetSpace_map_rightMul_quotientMeasure
-- name    : GroundTheory.Automorphic.RightCosetSpace.map_rightMul_quotientMeasure
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:47:05.965843+00:00
-- url     : https://prove2.me/theorems/02757635-4477-584f-a829-5acb8a0d662d
-- title:
--   Right Coset Space: map right Mul quotient Measure
-- statement:
--   The Right Coset Space construction uses the map right Mul quotient Measure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/QuotientMeasure.lean#L409-L430
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/QuotientMeasure.lean#L409-L430

import Mathlib
import Definitions.hex_70.hex_17.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RightCosetSpaceCompact
import Definitions.hex_0b.hex_1b.Def_GroundTheory_AutomorphicForms_QuotientMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set TopologicalSpace
open scoped ENNReal Pointwise Uniformity
open GroundTheory GroundTheory.Automorphic
noncomputable section
variable {G : Type*} [Group G]
open GroundTheory.Automorphic.RightCosetSpace
variable (Γ : Subgroup G)
variable {Γ}
variable (Γ)
variable {Γ}
variable (Γ)
variable [TopologicalSpace G] [IsTopologicalGroup G]
variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [DiscreteTopology Γ]
variable [LocallyCompactSpace G] [T2Space G]
variable (μ : Measure G)
variable {Γ} [μ.IsMulLeftInvariant]

theorem GroundTheory.Automorphic.RightCosetSpace.map_rightMul_quotientMeasure [μ.IsMulRightInvariant] (g : G) :
    Measure.map (rightMul Γ g) (quotientMeasure Γ μ) = quotientMeasure Γ μ := by sorry
