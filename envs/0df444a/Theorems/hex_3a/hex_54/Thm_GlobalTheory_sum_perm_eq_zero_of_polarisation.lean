-- Prove2me | Theorems.hex_3a.hex_54.Thm_GlobalTheory_sum_perm_eq_zero_of_polarisation
-- name    : GlobalTheory.sum_perm_eq_zero_of_polarisation
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:41:47.72955+00:00
-- url     : https://prove2.me/theorems/3a54bed0-d3db-5234-8c9b-8f90b85a00f8
-- title:
--   Global Theory: sum perm eq zero of polarisation
-- statement:
--   The Global Theory construction uses the sum perm eq zero of polarisation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PermSumZeroOfPolynomialIdentity.lean#L61-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PermSumZeroOfPolynomialIdentity.lean#L61-L85

import Mathlib
import Definitions.hex_45.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PermSumZeroOfPolynomialIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset BigOperators
open GlobalTheory

theorem GlobalTheory.sum_perm_eq_zero_of_polarisation :
    ∀ (D : ℕ) (E : (Fin D → Fin D) → ℝ),
      (∀ n : Fin D → ℤ, ∑ a : Fin D → Fin D, (∏ j, (n (a j) : ℝ)) * E a = 0) →
        ∑ σ : Equiv.Perm (Fin D), E σ = 0 := by sorry
