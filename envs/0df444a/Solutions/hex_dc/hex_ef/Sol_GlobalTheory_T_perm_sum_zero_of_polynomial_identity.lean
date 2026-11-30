-- Prove2me | solution 1 for GlobalTheory.T.perm_sum_zero_of_polynomial_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:38:15.546734+00:00
-- url     : https://prove2.me/submissions/a0c581ac-3e38-4739-b41d-79200d8f0491

import Mathlib
import Definitions.hex_45.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PermSumZeroOfPolynomialIdentity
import Mathlib
import Definitions.hex_0b.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PermSumZeroOfPolynomialIdentityStatement
import Theorems.hex_3a.hex_54.Thm_GlobalTheory_sum_perm_eq_zero_of_polarisation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : ℕ) (E : (Fin D → Fin D) → ℝ), (∀ n : Fin D → ℤ, ∑ a : Fin D → Fin D, (∏ j, (n (a j) : ℝ)) * E a = 0) → ∑ σ : Equiv.Perm (Fin D), E σ = 0 := by
  first | exact @GlobalTheory.sum_perm_eq_zero_of_polarisation | exact GlobalTheory.sum_perm_eq_zero_of_polarisation | (intros; apply GlobalTheory.sum_perm_eq_zero_of_polarisation <;> assumption)
end _root_.GlobalTheory.T
