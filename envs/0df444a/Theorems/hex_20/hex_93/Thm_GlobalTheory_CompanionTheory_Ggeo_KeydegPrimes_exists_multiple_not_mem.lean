-- Prove2me | Theorems.hex_20.hex_93.Thm_GlobalTheory_CompanionTheory_Ggeo_KeydegPrimes_exists_multiple_not_mem
-- name    : GlobalTheory.CompanionTheory.Ggeo.KeydegPrimes.exists_multiple_not_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:08:43.32595+00:00
-- url     : https://prove2.me/theorems/2093aaf3-dc5a-4a99-a871-d24ec9ef8012
-- title:
--   Keydeg Primes: exists multiple not mem
-- statement:
--   The Keydeg Primes construction uses the exists multiple not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsSectionNotInSet.lean#L6-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsSectionNotInSet.lean#L6-L62

import Mathlib
import Definitions.hex_04.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSectionNotInSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo GlobalTheory.CompanionTheory.Ggeo.KeydegPrimes

theorem GlobalTheory.CompanionTheory.Ggeo.KeydegPrimes.exists_multiple_not_mem :
    ∀ (R : Type) [CommRing R] [IsDomain R] [IsDedekindDomain R] (M : Type) [AddCommGroup M] [Module R M], (∀ (a : R) (m : M), a ≠ 0 → a • m = 0 → m = 0) → ∀ t : M, t ≠ 0 → ∀ d₀ : R, d₀ ≠ 0 → (∀ (x d : R) (u : M), d ≠ 0 → d • u = x • t → d ∣ d₀ * x) → ∀ (V : Set M) (P : Ideal R), P.IsMaximal → P ≠ ⊥ → (∀ u ∈ V, ∀ c e : R, e ≠ 0 → (∀ π ∈ P, e ∣ c * π) → ∃ u' : M, e • u' = c • u) → ∃ (x : R) (u : M), d₀ • u = x • t ∧ u ∉ V := by sorry
