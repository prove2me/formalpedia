-- Prove2me | Theorems.hex_05.hex_ef.Thm_GroundTheory_Automorphic_RightCosetSpace_kernelOperator_eq_contKernelOp
-- name    : GroundTheory.Automorphic.RightCosetSpace.kernelOperator_eq_contKernelOp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:34:40.83856+00:00
-- url     : https://prove2.me/theorems/05ef88c9-51ce-41af-b533-83fe3bcd7969
-- title:
--   Right Coset Space: kernel Operator eq cont Kernel Op
-- statement:
--   The Right Coset Space construction uses the kernel Operator eq cont Kernel Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaConvolution.lean#L161-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaConvolution.lean#L161-L163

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

theorem GroundTheory.Automorphic.RightCosetSpace.kernelOperator_eq_contKernelOp (f : CompactlySupportedContinuousMap G ℂ) :
    kernelOperator Γ μ f = contKernelOp (quotientMeasure Γ μ) (quotientKernelC Γ f) := by sorry
