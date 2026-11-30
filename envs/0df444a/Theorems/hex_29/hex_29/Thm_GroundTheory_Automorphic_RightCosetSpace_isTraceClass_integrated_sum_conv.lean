-- Prove2me | Theorems.hex_29.hex_29.Thm_GroundTheory_Automorphic_RightCosetSpace_isTraceClass_integrated_sum_conv
-- name    : GroundTheory.Automorphic.RightCosetSpace.isTraceClass_integrated_sum_conv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:46:37.41538+00:00
-- url     : https://prove2.me/theorems/2929f540-0e48-564f-9122-bbe4a26feca8
-- title:
--   Right Coset Space: is Trace Class integrated sum conv
-- statement:
--   The Right Coset Space construction uses the is Trace Class integrated sum conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactFormulaSums.lean#L42-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactFormulaSums.lean#L42-L54

import Mathlib
import Definitions.hex_8b.hex_f7.Def_GroundTheory_AutomorphicForms_TraceFormulaCompact
import Definitions.hex_37.hex_33.Def_GroundTheory_AutomorphicForms_CompactFormulaSums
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
  (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (RightCosetSpace Γ)]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

theorem GroundTheory.Automorphic.RightCosetSpace.isTraceClass_integrated_sum_conv {ι : Type*} (s : Finset ι)
    (φ ψ : ι → CompactlySupportedContinuousMap G ℂ) :
    IsTraceClass ((rightRegularRep Γ μ).integrated μ
      (UnitaryRep.ccToL1 μ (∑ i ∈ s, conv μ (φ i) (ψ i)))) := by sorry
