-- Prove2me | Theorems.hex_17.hex_b1.Thm_GlobalTheory_TraceDiagonal_trace_eq_integral_diagonal
-- name    : GlobalTheory.TraceDiagonal.trace_eq_integral_diagonal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:26:17.238713+00:00
-- url     : https://prove2.me/theorems/17b13ce2-7576-5429-81e6-3de98c8b7786
-- title:
--   Trace Diagonal: trace eq integral diagonal
-- statement:
--   The Trace Diagonal construction uses the trace eq integral diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCompOfIsTraceClass.lean#L454-L496
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCompOfIsTraceClass.lean#L454-L496

import Mathlib
import Definitions.hex_29.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TraceKernelDecomposition
import Definitions.hex_66.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
import Definitions.hex_3e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableDescendOrbitSum
import Definitions.hex_52.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelLocallyFiniteContinuous
import Definitions.hex_58.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCompOfIsTraceClass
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
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
variable [IsFiniteMeasure ν]
variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {s : X → Y}
variable [SecondCountableTopology Y]

theorem GlobalTheory.TraceDiagonal.trace_eq_integral_diagonal [SigmaCompactSpace Y] (hs : MeasurableEmbedding s)
    {T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} (htr : IsTraceClass T) {k : Y × Y → ℂ}
    (hk : Continuous k) (hT : ∀ φ : Lp ℂ 2 ν, T φ =ᵐ[ν] fun x => ∫ y, k (s x, s y) * φ y ∂ν) :
    Integrable (fun x => k (s x, s x)) ν ∧ trace T = ∫ x, k (s x, s x) ∂ν := by sorry
