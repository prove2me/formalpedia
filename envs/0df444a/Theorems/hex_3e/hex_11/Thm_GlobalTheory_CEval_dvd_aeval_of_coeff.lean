-- Prove2me | Theorems.hex_3e.hex_11.Thm_GlobalTheory_CEval_dvd_aeval_of_coeff
-- name    : GlobalTheory.CEval.dvd_aeval_of_coeff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:56:55.812476+00:00
-- url     : https://prove2.me/theorems/3e119895-fcd9-5e12-ae19-9e8bd986d34a
-- title:
--   CEval: dvd aeval of coeff
-- statement:
--   The CEval construction uses the dvd aeval of coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicContinuousEvaluationExistsUniqueSubstNatura.lean#L73-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicContinuousEvaluationExistsUniqueSubstNatura.lean#L73-L90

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

theorem GlobalTheory.CEval.dvd_aeval_of_coeff (p : ℕ) (x : σ → A) (S : ℕ) (hS : ∀ i, (p : A) ∣ x i ^ S) (m : ℕ)
    (P : MvPolynomial σ R) (hP : ∀ α : σ →₀ ℕ, (∀ i, α i ≤ m * S) → P.coeff α = 0) :
    (p : A) ^ m ∣ MvPolynomial.aeval x P := by sorry
