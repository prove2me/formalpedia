-- Prove2me | Theorems.hex_1e.hex_41.Thm_GlobalTheory_T_minimal_primes_of_multihomog_sup
-- name    : GlobalTheory.T.minimal_primes_of_multihomog_sup
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:12:07.088341+00:00
-- url     : https://prove2.me/theorems/1e4108a4-fa2e-5c41-86b5-8a20f00653f6
-- title:
--   T: minimal primes of multihomog sup
-- statement:
--   The T construction uses the minimal primes of multihomog sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MinimalPrimesOfMultihomogSupStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MinimalPrimesOfMultihomogSupStatement.lean#L7-L8

import Mathlib
import Definitions.hex_2f.hex_06.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinimalPrimesOfMultihomogSup
import Definitions.hex_ca.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FiniteMinimalPrimes
import Definitions.hex_fb.hex_75.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChPrime
import Definitions.hex_e2.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinimalPrimesOfMultihomogSupStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.AnForm.R GlobalTheory.CompanionTheory.Ar.Cmp
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.minimal_primes_of_multihomog_sup : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)), IsMultiHomogIdeal P → IsMultiHomogIdeal D → ∀ Q ∈ (P ⊔ D).minimalPrimes, IsMultiHomogIdeal Q := by sorry
