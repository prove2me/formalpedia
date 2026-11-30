-- Prove2me | Theorems.hex_3c.hex_aa.Thm_GroundTheory_Automorphic_RightCosetSpace_isTraceClass_integrated_conv
-- name    : GroundTheory.Automorphic.RightCosetSpace.isTraceClass_integrated_conv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:33:32.546415+00:00
-- url     : https://prove2.me/theorems/3caaa16d-2c2e-59d7-8d02-77047d6bc482
-- title:
--   Right Coset Space: is Trace Class integrated conv
-- statement:
--   The Right Coset Space construction uses the is Trace Class integrated conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaConvolution.lean#L174-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaConvolution.lean#L174-L178

import Mathlib
import Definitions.hex_b6.hex_a5.Def_GroundTheory_AutomorphicForms_QuotientKernel
import Definitions.hex_a2.hex_bd.Def_GroundTheory_AutomorphicForms_KernelTraceComp
import Definitions.hex_cf.hex_95.Def_GroundTheory_AutomorphicForms_LocallyConstantCompact
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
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
variable (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ]
  [CompactSpace (RightCosetSpace Γ)]

theorem GroundTheory.Automorphic.RightCosetSpace.isTraceClass_integrated_conv (f₁ f₂ : CompactlySupportedContinuousMap G ℂ) :
    IsTraceClass ((rightRegularRep Γ μ).integrated μ (UnitaryRep.ccToL1 μ (conv μ f₁ f₂))) := by sorry
