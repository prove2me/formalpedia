-- Prove2me | Theorems.hex_39.hex_b8.Thm_GlobalTheory_CEval_exists_isEval
-- name    : GlobalTheory.CEval.exists_isEval
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:56:58.533419+00:00
-- url     : https://prove2.me/theorems/39b89a5a-9c5d-5e89-a6cb-ad26dab14b8d
-- title:
--   CEval: exists is Eval
-- statement:
--   The CEval construction uses the exists is Eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicContinuousEvaluationExistsUniqueSubstNatura.lean#L92-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicContinuousEvaluationExistsUniqueSubstNatura.lean#L92-L172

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
variable {σ R A : Type} [Fintype σ] [CommRing R] [CommRing A] [Algebra R A]

theorem GlobalTheory.CEval.exists_isEval (p : ℕ) [IsAdicComplete (Ideal.span {(p : A)}) A] (x : σ → A)
    (hx : ∀ i, ∃ N : ℕ, (p : A) ∣ x i ^ N) :
    ∃ E : MvPowerSeries σ R →ₐ[R] A, IsEval p x E := by sorry
