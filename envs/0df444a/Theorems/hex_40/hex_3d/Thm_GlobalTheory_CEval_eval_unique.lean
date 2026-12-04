-- Prove2me | Theorems.hex_40.hex_3d.Thm_GlobalTheory_CEval_eval_unique
-- name    : GlobalTheory.CEval.eval_unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:34:53.148754+00:00
-- url     : https://prove2.me/theorems/403d18d9-a642-532d-b13b-e970d89d2508
-- title:
--   CEval: eval unique
-- statement:
--   The CEval construction uses the eval unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicContinuousEvaluationExistsUniqueSubstNatura.lean#L176-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicContinuousEvaluationExistsUniqueSubstNatura.lean#L176-L187

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNatura
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.CEval

theorem GlobalTheory.CEval.eval_unique {σ R A : Type} [Fintype σ] [CommRing R] [CommRing A] [Algebra R A] (p : ℕ)
    [IsHausdorff (Ideal.span {(p : A)}) A] (x : σ → A) (E₁ E₂ : MvPowerSeries σ R →ₐ[R] A)
    (h₁ : IsEval p x E₁) (h₂ : IsEval p x E₂) : E₁ = E₂ := by sorry
