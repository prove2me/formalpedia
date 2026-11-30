-- Prove2me | Theorems.hex_16.hex_84.Thm_GroundTheory_Automorphic_RightCosetSpace_isWeilMeasure_weilMeasure
-- name    : GroundTheory.Automorphic.RightCosetSpace.isWeilMeasure_weilMeasure
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:26:10.861795+00:00
-- url     : https://prove2.me/theorems/16841c48-61cd-5bb6-a40e-6dfa12b5ae5e
-- title:
--   Right Coset Space: is Weil Measure weil Measure
-- statement:
--   The Right Coset Space construction uses the is Weil Measure weil Measure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaWeil.lean#L109-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaWeil.lean#L109-L179

import Mathlib
import Definitions.hex_90.hex_a2.Def_GroundTheory_AutomorphicForms_TraceFormulaCentralizer
import Definitions.hex_99.hex_da.Def_GroundTheory_AutomorphicForms_TraceFormulaWeil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal NNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (RightCosetSpace Γ)]

theorem GroundTheory.Automorphic.RightCosetSpace.isWeilMeasure_weilMeasure (μ : Measure G) [μ.IsHaarMeasure] (γ : Γ)
    (ν : Measure (Subgroup.centralizer {(γ : G)})) [ν.IsHaarMeasure] :
    IsWeilMeasure (Subgroup.centralizer {(γ : G)}) μ ν (weilMeasure Γ μ γ ν) := by sorry
