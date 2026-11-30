-- Prove2me | Theorems.hex_08.hex_97.Thm_GlobalTheory_CompanionTheory_CovCmp_cov_of_solv
-- name    : GlobalTheory.CompanionTheory.CovCmp.cov_of_solv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:30:42.711758+00:00
-- url     : https://prove2.me/theorems/08975088-4cfa-5201-8707-051f0446bdc0
-- title:
--   Cov Cmp: cov of solv
-- statement:
--   The Cov Cmp construction uses the cov of solv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OneTmulMemRangeIff.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OneTmulMemRangeIff.lean#L21-L27

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_9c.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFgTmulEqZero
import Definitions.hex_9c.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneTmulMemRangeIff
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CovCmp

theorem GlobalTheory.CompanionTheory.CovCmp.cov_of_solv : ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A](B : Type) [CommRing B] [Algebra A B] (r : ℕ → A), (∀ (m n : ℕ) (a : Fin m → Fin n → A) (c : Fin m → A), Solv B a c → ∃ (B₁ : Type) (_ : CommRing B₁) (_ : Algebra A B₁), Cov p r B₁ ∧ Solv B₁ a c) → Cov p r B := by sorry
