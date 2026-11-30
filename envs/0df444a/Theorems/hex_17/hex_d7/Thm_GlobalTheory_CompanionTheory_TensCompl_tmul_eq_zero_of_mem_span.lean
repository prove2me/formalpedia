-- Prove2me | Theorems.hex_17.hex_d7.Thm_GlobalTheory_CompanionTheory_TensCompl_tmul_eq_zero_of_mem_span
-- name    : GlobalTheory.CompanionTheory.TensCompl.tmul_eq_zero_of_mem_span
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:25:28.908408+00:00
-- url     : https://prove2.me/theorems/17d709b3-43b9-47f8-a09d-85c52c9d7afa
-- title:
--   Tens Compl: tmul eq zero of mem span
-- statement:
--   The Tens Compl construction uses the tmul eq zero of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TmulEqZeroOfMemSpan.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TmulEqZeroOfMemSpan.lean#L9-L15

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_7a.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TmulEqZeroOfMemSpan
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TensCompl

theorem GlobalTheory.CompanionTheory.TensCompl.tmul_eq_zero_of_mem_span {R N A : Type} [CommRing R] [AddCommGroup N] [Module R N]
    [CommRing A] [Algebra R A] (c : R) (M : ℕ) (hN : ∀ x : N, c ^ M • x = 0) (n : N) (a : A)
    (ha : a ∈ Ideal.span {algebraMap R A c ^ M}) : n ⊗ₜ[R] a = 0 := by sorry
