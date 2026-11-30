-- Prove2me | Theorems.hex_16.hex_b4.Thm_GroundTheory_Automorphic_RightCosetSpace_continuous_rightRegular_apply
-- name    : GroundTheory.Automorphic.RightCosetSpace.continuous_rightRegular_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:20:34.904271+00:00
-- url     : https://prove2.me/theorems/16b4f146-e1f6-58de-a915-b64811bae28b
-- title:
--   Right Coset Space: continuous right Regular apply
-- statement:
--   The Right Coset Space construction uses the continuous right Regular apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/QuotientRightRegular.lean#L159-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/QuotientRightRegular.lean#L159-L180

import Mathlib
import Definitions.hex_0b.hex_1b.Def_GroundTheory_AutomorphicForms_QuotientMeasure
import Definitions.hex_67.hex_a7.Def_GroundTheory_AutomorphicForms_QuotientRightRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set
open scoped ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] (μ : Measure G) [μ.IsMulLeftInvariant]
  [μ.IsMulRightInvariant]
variable [IsFiniteMeasureOnCompacts μ]

theorem GroundTheory.Automorphic.RightCosetSpace.continuous_rightRegular_apply (φ : Lp ℂ 2 (quotientMeasure Γ μ)) :
    Continuous fun g ↦ rightRegular Γ μ g φ := by sorry
