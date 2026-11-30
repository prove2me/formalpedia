-- Prove2me | Theorems.hex_3a.hex_a5.Thm_GlobalTheory_exists_integral_factor_of_idempotent
-- name    : GlobalTheory.exists_integral_factor_of_idempotent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:25:45.40147+00:00
-- url     : https://prove2.me/theorems/3aa58390-6ade-5398-8581-55c10448d8f7
-- title:
--   Global Theory: exists integral factor of idempotent
-- statement:
--   The Global Theory construction uses the exists integral factor of idempotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIntegralFactorOfIdempotentSubfield.lean#L43-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIntegralFactorOfIdempotentSubfield.lean#L43-L95

import Mathlib
import Definitions.hex_1f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralFactorOfIdempotentSubfield
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.exists_integral_factor_of_idempotent {K : Type} [Field K] (O : ValuationSubring K) (d : ℕ)
    (e : Matrix (Fin d) (Fin d) K) (he : e * e = e) :
    ∃ (r : ℕ) (R : Matrix (Fin r) (Fin d) K) (S : Matrix (Fin d) (Fin r) K),
      (∀ i j, R i j ∈ O) ∧ (∀ i j, S i j ∈ O) ∧ R * S = 1 ∧ R * e = R ∧ e * S * R = e := by sorry
