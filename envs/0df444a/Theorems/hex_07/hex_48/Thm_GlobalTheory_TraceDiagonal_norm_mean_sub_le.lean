-- Prove2me | Theorems.hex_07.hex_48.Thm_GlobalTheory_TraceDiagonal_norm_mean_sub_le
-- name    : GlobalTheory.TraceDiagonal.norm_mean_sub_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:25:26.902648+00:00
-- url     : https://prove2.me/theorems/0748b255-3e88-5f35-b3c1-f6afe77b9bb5
-- title:
--   Trace Diagonal: norm mean sub le
-- statement:
--   The Trace Diagonal construction uses the norm mean sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCompOfIsTraceClass.lean#L184-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCompOfIsTraceClass.lean#L184-L224

import Mathlib
import Definitions.hex_29.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TraceKernelDecomposition
import Definitions.hex_66.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
import Definitions.hex_3e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableDescendOrbitSum
import Definitions.hex_52.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelLocallyFiniteContinuous
import Definitions.hex_58.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCompOfIsTraceClass
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real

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

theorem GlobalTheory.TraceDiagonal.norm_mean_sub_le {F : X → X → ℂ} (hF : StronglyMeasurable (Function.uncurry F)) {A : Set X}
    (hA : MeasurableSet A) {M ε : ℝ} (hM : ∀ x ∈ A, ∀ y ∈ A, ‖F x y‖ ≤ M)
    (hε : ∀ x ∈ A, ∀ y ∈ A, ‖F x y - F x x‖ ≤ ε) :
    ‖(ν.real A : ℂ)⁻¹ * ∫ x in A, ∫ y in A, F x y ∂ν ∂ν - ∫ x in A, F x x ∂ν‖ ≤ ε * ν.real A := by sorry
