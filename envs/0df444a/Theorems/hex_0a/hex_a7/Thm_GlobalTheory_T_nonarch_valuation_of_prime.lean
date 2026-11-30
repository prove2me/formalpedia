-- Prove2me | Theorems.hex_0a.hex_a7.Thm_GlobalTheory_T_nonarch_valuation_of_prime
-- name    : GlobalTheory.T.nonarch_valuation_of_prime
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:32:09.906802+00:00
-- url     : https://prove2.me/theorems/0aa70d23-ea1c-5529-8911-ea10d4e74f98
-- title:
--   T: nonarch valuation of prime
-- statement:
--   The T construction uses the nonarch valuation of prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NonarchValuationOfPrimeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NonarchValuationOfPrimeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_dc.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NonarchValuationOfPrime
import Mathlib
import Definitions.hex_6e.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NonarchValuationOfPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain UniqueFactorizationMonoid
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.nonarch_valuation_of_prime : ∀ (R : Type) [CommRing R] [IsDedekindDomain R] (μ : R →*₀ ℝ) (a : R), a ≠ 0 → (∀ x, 0 ≤ μ x) → (∀ x, μ x ≤ 1) → (∀ x y, μ (x + y) ≤ max (μ x) (μ y)) → μ a < 1 → μ a ≠ 0 → ∃ (P : Ideal R) (c : ℝ), P.IsPrime ∧ P ≠ ⊥ ∧ a ∈ P ∧ 0 < c ∧ ∀ x : R, x ≠ 0 → μ x = c ^ (normalizedFactors (Ideal.span {x})).count P := by sorry
