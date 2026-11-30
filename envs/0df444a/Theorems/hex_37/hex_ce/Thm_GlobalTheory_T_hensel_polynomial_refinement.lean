-- Prove2me | Theorems.hex_37.hex_ce.Thm_GlobalTheory_T_hensel_polynomial_refinement
-- name    : GlobalTheory.T.hensel_polynomial_refinement
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:56:08.78635+00:00
-- url     : https://prove2.me/theorems/37ce3b3e-1327-461b-8572-268cf7ba80f9
-- title:
--   T: hensel polynomial refinement
-- statement:
--   The T construction uses the hensel polynomial refinement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HenselPolynomialRefinementStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HenselPolynomialRefinementStatement.lean#L7-L8

import Mathlib
import Definitions.hex_70.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HenselPolynomialRefinement
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_1e.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HenselPolynomialRefinementStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hensel_polynomial_refinement : ∀ (B : Type) [CommRing B] (T : Type) [CommRing T] (π : B) (g : B →+* T), IsCompl π g → π ∈ nonZeroDivisors B → AIC B → VAL π → ∀ P : Polynomial T, P.Monic → 0 < P.natDegree → ∀ (M : ℕ) (a : B), P.eval (g a) ∈ Ideal.span {g π ^ (P.natDegree * M)} → ∃ a₁ : B, a₁ - a ∈ Ideal.span {π ^ M} ∧ P.eval (g a₁) ∈ Ideal.span {g π ^ (P.natDegree * (M + 1))} := by sorry
