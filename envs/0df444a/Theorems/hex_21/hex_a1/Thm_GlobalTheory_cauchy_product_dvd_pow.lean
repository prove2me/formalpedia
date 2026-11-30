-- Prove2me | Theorems.hex_21.hex_a1.Thm_GlobalTheory_cauchy_product_dvd_pow
-- name    : GlobalTheory.cauchy_product_dvd_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:02:58.624899+00:00
-- url     : https://prove2.me/theorems/21a1f6c6-0ba3-4223-9a0c-0420c536bb0e
-- title:
--   Global Theory: cauchy product dvd pow
-- statement:
--   The Global Theory construction uses the cauchy product dvd pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CauchyProductPartialSumsDvdPow.lean#L3-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CauchyProductPartialSumsDvdPow.lean#L3-L29

import Mathlib
import Definitions.hex_14.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CauchyProductPartialSumsDvdPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem GlobalTheory.cauchy_product_dvd_pow : ∀ {R : Type} [CommRing R] (x : R) (α β : ℕ → R) (A B : R), (∀ r : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, x ^ r ∣ A - ∑ p ∈ Finset.range n, α p) → (∀ r : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, x ^ r ∣ B - ∑ q ∈ Finset.range n, β q) → ∀ r : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, x ^ r ∣ A * B - ∑ k ∈ Finset.range n, ∑ p ∈ Finset.range (k + 1), α p * β (k - p) := by sorry
