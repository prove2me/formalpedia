-- Prove2me | Theorems.hex_3d.hex_c3.Thm_GlobalTheory_TraceDiagonal_tsum_setIntegral_eq
-- name    : GlobalTheory.TraceDiagonal.tsum_setIntegral_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:26:13.220735+00:00
-- url     : https://prove2.me/theorems/3dc30c2d-38e6-5bed-ba91-0c924c52c7f3
-- title:
--   Trace Diagonal: tsum set Integral eq
-- statement:
--   The Trace Diagonal construction uses the tsum set Integral eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCompOfIsTraceClass.lean#L348-L452
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCompOfIsTraceClass.lean#L348-L452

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

theorem GlobalTheory.TraceDiagonal.tsum_setIntegral_eq (hs : MeasurableEmbedding s) {T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} {k : Y × Y → ℂ}
    (hk : Continuous k) (hT : ∀ φ : Lp ℂ 2 ν, T φ =ᵐ[ν] fun x => ∫ y, k (s x, s y) * φ y ∂ν)
    {ι : Type*} {a b : ι → Lp ℂ 2 ν} (h : Summable fun j => ‖b j‖ * ‖a j‖)
    (hab : ∀ ψ φ, HasSum (fun j => ⟪ψ, a j⟫_ℂ * ⟪b j, φ⟫_ℂ) ⟪ψ, T φ⟫_ℂ)
    {Ω : Set Y} (hΩ : IsCompact Ω) {E : Set X} (hE : MeasurableSet E) (hEΩ : E ⊆ s ⁻¹' Ω) :
    ∑' j, ∫ x in E, ⟪b j x, a j x⟫_ℂ ∂ν = ∫ x in E, k (s x, s x) ∂ν := by sorry
