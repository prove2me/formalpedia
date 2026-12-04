-- Prove2me | Theorems.hex_21.hex_44.Thm_GlobalTheory_TraceDiagonal_exists_diagonal
-- name    : GlobalTheory.TraceDiagonal.exists_diagonal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:26:14.689407+00:00
-- url     : https://prove2.me/theorems/2144f875-3432-5ce8-9a64-bf16696f7807
-- title:
--   Trace Diagonal: exists diagonal
-- statement:
--   The Trace Diagonal construction uses the exists diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCompOfIsTraceClass.lean#L160-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCompOfIsTraceClass.lean#L160-L180

import Mathlib
import Definitions.hex_29.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TraceKernelDecomposition
import Definitions.hex_66.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
import Definitions.hex_3e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableDescendOrbitSum
import Definitions.hex_52.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelLocallyFiniteContinuous
import Definitions.hex_58.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCompOfIsTraceClass
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem GlobalTheory.TraceDiagonal.exists_diagonal {ι : Type*} {a b : ι → Lp ℂ 2 ν} (h : Summable fun j => ‖b j‖ * ‖a j‖) :
    ∃ d : X → ℂ, Integrable d ν ∧ ∀ E, HasSum (fun j => ∫ x in E, ⟪b j x, a j x⟫_ℂ ∂ν) (∫ x in E, d x ∂ν) := by sorry
