-- Prove2me | Theorems.hex_1f.hex_a0.Thm_GlobalTheory_eq_zero_of_sum_mul_embeddings_eq_zero
-- name    : GlobalTheory.eq_zero_of_sum_mul_embeddings_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:20:18.361798+00:00
-- url     : https://prove2.me/theorems/1fa015f5-6f6f-504a-b7f6-baf86674f910
-- title:
--   Global Theory: eq zero of sum mul embeddings eq zero
-- statement:
--   The Global Theory construction uses the eq zero of sum mul embeddings eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfSumMulEmbeddingsEqZero.lean#L7-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfSumMulEmbeddingsEqZero.lean#L7-L46

import Mathlib
import Definitions.hex_d9.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfSumMulEmbeddingsEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Module

theorem GlobalTheory.eq_zero_of_sum_mul_embeddings_eq_zero (F Ω L : Type) [Field F] [CharZero F] [Field Ω]
    [IsAlgClosed Ω] [Algebra F Ω] [Field L] [Algebra F L] [FiniteDimensional F L] (m : ℕ)
    (e : Fin m → Ω) (he : LinearIndependent F e) (_halg : ∀ t, IsAlgebraic F (e t))
    (a : Fin m → L) (h : ∀ σ : L →ₐ[F] Ω, ∑ t, e t * σ (a t) = 0) : a = 0 := by sorry
