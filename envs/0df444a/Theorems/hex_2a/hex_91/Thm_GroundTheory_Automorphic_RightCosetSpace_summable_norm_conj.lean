-- Prove2me | Theorems.hex_2a.hex_91.Thm_GroundTheory_Automorphic_RightCosetSpace_summable_norm_conj
-- name    : GroundTheory.Automorphic.RightCosetSpace.summable_norm_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:24:55.985642+00:00
-- url     : https://prove2.me/theorems/2a91ce50-4249-5859-8d4c-73e96ce18e75
-- title:
--   Right Coset Space: summable norm conj
-- statement:
--   The Right Coset Space construction uses the summable norm conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaGeometric.lean#L110-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaGeometric.lean#L110-L114

import Mathlib
import Definitions.hex_51.hex_c4.Def_GroundTheory_AutomorphicForms_KernelTrace
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ]
variable (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
variable [CompactSpace (RightCosetSpace Γ)]
omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CompactSpace (RightCosetSpace Γ)]

theorem GroundTheory.Automorphic.RightCosetSpace.summable_norm_conj (f : CompactlySupportedContinuousMap G ℂ) (x : G) :
    Summable fun γ : Γ => ‖f (x⁻¹ * γ * x)‖ := by sorry
