-- Prove2me | Theorems.hex_2a.hex_31.Thm_GlobalTheory_TauPeriod_exists_tau_coboundary
-- name    : GlobalTheory.TauPeriod.exists_tau_coboundary
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:33:05.334723+00:00
-- url     : https://prove2.me/theorems/2a31cf56-03cf-5b0e-b228-2b01b8dde969
-- title:
--   Tau Period: exists tau coboundary
-- statement:
--   The Tau Period construction uses the exists tau coboundary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicCocycleTranslationCoboundary.lean#L17-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicCocycleTranslationCoboundary.lean#L17-L161

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm
import Definitions.hex_f5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoeffExpDecayOnCompactStatement
import Definitions.hex_1c.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumFourierSeriesOfExpDecayStatement
import Definitions.hex_15.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFourierCoeffFamilyStatement
import Definitions.hex_4c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodCharacterBoundedAwayOneStatement
import Definitions.hex_a3.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnSummableFourierSeriesStatement
import Definitions.hex_c6.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicCocycleTranslationCoboundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TauPeriod Complex
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.TauPeriod

theorem GlobalTheory.TauPeriod.exists_tau_coboundary : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g : ℕ} {U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap U τ → ∀ a : Fin g → Pt E g → ℂ, (∀ k, DifferentiableOn ℂ (a k) (cov U g)) → (∀ k j, ∀ P ∈ cov U g, a k (P.1, P.2 + Pi.single j 1) = a k P) → (∀ k j, ∀ P ∈ cov U g, a k (transl τ (Pi.single (Sum.inl j) 1) P) + a j P = a j (transl τ (Pi.single (Sum.inl k) 1) P) + a k P) → ∀ b₀ ∈ U, ∃ r > 0, Metric.ball b₀ r ⊆ U ∧ ∃ (ψ : Pt E g → ℂ) (s : Fin g → E → ℂ), DifferentiableOn ℂ ψ (cov (Metric.ball b₀ r) g) ∧ (∀ j, ∀ P ∈ cov (Metric.ball b₀ r) g, ψ (P.1, P.2 + Pi.single j 1) = ψ P) ∧ (∀ k, ContinuousOn (s k) (Metric.ball b₀ r)) ∧ ∀ k, ∀ P ∈ cov (Metric.ball b₀ r) g, ψ (transl τ (Pi.single (Sum.inl k) 1) P) = ψ P + a k P - s k P.1 := by sorry
