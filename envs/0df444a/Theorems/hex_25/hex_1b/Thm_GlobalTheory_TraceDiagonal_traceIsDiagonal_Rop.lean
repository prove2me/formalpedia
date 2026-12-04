-- Prove2me | Theorems.hex_25.hex_1b.Thm_GlobalTheory_TraceDiagonal_traceIsDiagonal_Rop
-- name    : GlobalTheory.TraceDiagonal.traceIsDiagonal_Rop
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:26:07.556137+00:00
-- url     : https://prove2.me/theorems/251b7b3c-2d4f-57e5-80b4-becce0668a5b
-- title:
--   Trace Diagonal: trace Is Diagonal Rop
-- statement:
--   The Trace Diagonal construction uses the trace Is Diagonal Rop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCompOfIsTraceClass.lean#L500-L532
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCompOfIsTraceClass.lean#L500-L532

import Mathlib
import Definitions.hex_29.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TraceKernelDecomposition
import Definitions.hex_66.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
import Definitions.hex_3e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableDescendOrbitSum
import Definitions.hex_52.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelLocallyFiniteContinuous
import Definitions.hex_58.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCompOfIsTraceClass
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ContinuousLinearMap Filter GlobalTheory.OpTrace GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.IndefiniteRowSideFullHecke.TraceKernelDecomposition
open scoped InnerProductSpace Topology ComplexConjugate
open GlobalTheory GlobalTheory.TraceDiagonal

theorem GlobalTheory.TraceDiagonal.traceIsDiagonal_Rop {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    {Γ : Subgroup G} [DiscreteTopology Γ] {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    [IsFiniteMeasure (quotMeasure Γ μ)] {f : G → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    (htr : IsTraceClass (Rop Γ μ f)) : TraceIsDiagonal (ν := quotMeasure Γ μ) (Rop Γ μ f) (kernelQ Γ f) := by sorry
