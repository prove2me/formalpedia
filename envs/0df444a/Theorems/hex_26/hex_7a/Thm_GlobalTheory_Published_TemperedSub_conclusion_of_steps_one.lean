-- Prove2me | Theorems.hex_26.hex_7a.Thm_GlobalTheory_Published_TemperedSub_conclusion_of_steps_one
-- name    : GlobalTheory.Published.TemperedSub.conclusion_of_steps_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:48:30.383865+00:00
-- url     : https://prove2.me/theorems/267a6aa3-9331-568e-b145-17d0f23fcb05
-- title:
--   Tempered Sub: conclusion of steps one
-- statement:
--   The Tempered Sub construction uses the conclusion of steps one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ConclusionOfStepsOne.lean#L50-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ConclusionOfStepsOne.lean#L50-L64

import Mathlib
import Definitions.hex_25.hex_6e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_TemperedSubrepresentation
import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ConclusionOfStepsOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.TemperedSub
variable {n a : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.Published.TemperedSub.conclusion_of_steps_one (D : Datum ε) (h : D.j = fun _ => 1) :
    ∃ (b : ℕ) (W' : Flag n b), IsIsoFlag ε (fun _ => 1) W' ∧ (∀ i, D.W i ∈ Set.range W') ∧
    ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℂ U) (_ : CompleteSpace U)
      (τ : Matrix (Fin n) (Fin n) ℂ → (U →L[ℂ] U)) (y : Fin b → ℝ), IsIrrTempered (leviOne ε W') τ ∧
      ∀ μ : Measure ↥(KG ε ⊓ D.M), μ.IsHaarMeasure → IsProbabilityMeasure μ →
        ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
          (ρ : Matrix (Fin n) (Fin n) ℂ → (X →L[ℂ] X))
          (ι : indFun D.M (fun _ => 1) W' τ (fun l => Complex.I * y l) →ₗ[ℂ] X),
          IsIndModel D.M (KG ε ⊓ D.M) μ _ ρ ι →
          ∃ T : D.V →ₗᵢ[ℂ] X, ∀ m ∈ D.M, ∀ v, T (D.σ (uMat m) v) = ρ (uMat m) (T v) := by sorry
