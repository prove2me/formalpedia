-- Prove2me | solution 1 for GlobalTheory.T.eq_of_forall_cexp_neg_two_pi_I_mul_div_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:24:19.110808+00:00
-- url     : https://prove2.me/submissions/f0b9e3c4-1b7b-45dc-958c-eccb042d993e

import Mathlib
import Definitions.hex_65.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealEqOfExpNegTwoPiIDivEq
import Mathlib
import Definitions.hex_06.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealEqOfExpNegTwoPiIDivEqStatement
import Theorems.hex_87.hex_11.Thm_GlobalTheory_real_eq_of_exp_neg_two_pi_I_div_eq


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
theorem _root_.solution : ∀ x y : ℝ, (∀ k : ℕ, 0 < k →
    Complex.exp (-(2 * Real.pi * Complex.I) * (x : ℂ) / k) = Complex.exp (-(2 * Real.pi * Complex.I) * (y : ℂ) / k)) →
    x = y := by
  first | exact @GlobalTheory.real_eq_of_exp_neg_two_pi_I_div_eq | exact GlobalTheory.real_eq_of_exp_neg_two_pi_I_div_eq | (intros; apply GlobalTheory.real_eq_of_exp_neg_two_pi_I_div_eq <;> assumption)
end _root_.GlobalTheory.T
