-- Prove2me | Theorems.hex_02.hex_50.Thm_GlobalTheory_CompanionTheory_AicStep_aic_step
-- name    : GlobalTheory.CompanionTheory.AicStep.aic_step
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:51:24.401437+00:00
-- url     : https://prove2.me/theorems/02503bf4-dc86-5320-989f-16cdfaec16b1
-- title:
--   Aic Step: aic step
-- statement:
--   The Aic Step construction uses the aic step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HenselPolynomialRefinement.lean#L13-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HenselPolynomialRefinement.lean#L13-L59

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_b9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEvalEqProdOfNatDegreeEq
import Definitions.hex_79.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulProdCongr
import Definitions.hex_70.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HenselPolynomialRefinement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AicStep
open Polynomial

theorem GlobalTheory.CompanionTheory.AicStep.aic_step : ∀ (B : Type) [CommRing B] (T : Type) [CommRing T] (π : B) (g : B →+* T), IsCompl π g → π ∈ nonZeroDivisors B → AIC B → VAL π → ∀ P : Polynomial T, P.Monic → 0 < P.natDegree → ∀ (M : ℕ) (a : B), P.eval (g a) ∈ Ideal.span {g π ^ (P.natDegree * M)} → ∃ a₁ : B, a₁ - a ∈ Ideal.span {π ^ M} ∧ P.eval (g a₁) ∈ Ideal.span {g π ^ (P.natDegree * (M + 1))} := by sorry
