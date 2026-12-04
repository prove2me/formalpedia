-- Prove2me | Theorems.hex_1f.hex_7a.Thm_GlobalTheory_TraceDiagonal_tendsto_inner_of_dense
-- name    : GlobalTheory.TraceDiagonal.tendsto_inner_of_dense
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:26:16.356749+00:00
-- url     : https://prove2.me/theorems/1f7ad05e-c02d-5d8f-a299-0900e99c0ebf
-- title:
--   Trace Diagonal: tendsto inner of dense
-- statement:
--   The Trace Diagonal construction uses the tendsto inner of dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCompOfIsTraceClass.lean#L125-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCompOfIsTraceClass.lean#L125-L152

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
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
omit [CompleteSpace H]

theorem GlobalTheory.TraceDiagonal.tendsto_inner_of_dense {P : ℕ → (H →L[ℂ] H)} (hP : ∀ m, ‖P m‖ ≤ 1) {S : Set H} (hS : Dense S)
    {q : H → H → ℂ} (hq : Continuous (Function.uncurry q))
    (h : ∀ b ∈ S, ∀ a ∈ S, Tendsto (fun m => ⟪b, P m a⟫_ℂ) atTop (𝓝 (q b a))) (b a : H) :
    Tendsto (fun m => ⟪b, P m a⟫_ℂ) atTop (𝓝 (q b a)) := by sorry
