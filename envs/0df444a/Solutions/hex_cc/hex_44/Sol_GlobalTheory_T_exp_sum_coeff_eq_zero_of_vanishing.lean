-- Prove2me | solution 1 for GlobalTheory.T.exp_sum_coeff_eq_zero_of_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:24:45.462163+00:00
-- url     : https://prove2.me/submissions/bef201da-5021-4d22-843b-167764038968

import Mathlib
import Definitions.hex_cc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpSumCoeffEqZeroOfVanishing
import Mathlib
import Definitions.hex_66.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpSumCoeffEqZeroOfVanishingStatement
import Theorems.hex_ed.hex_e2.Thm_GlobalTheory_ExpSumUniq_coeff_eq_zero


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
theorem _root_.solution : ∀ (N : ℕ) (Ξ : Type) (lam : Ξ → Fin N → ℝ) (c : Ξ → ℂ), Function.Injective lam → Summable c →
    (∀ t : Fin N → ℝ, ∑' ξ, c ξ * Complex.exp (2 * Real.pi * Complex.I * ∑ j, (lam ξ j : ℂ) * (t j : ℂ)) = 0) →
    ∀ ξ, c ξ = 0 := by
  first | exact @GlobalTheory.ExpSumUniq.coeff_eq_zero | exact GlobalTheory.ExpSumUniq.coeff_eq_zero | (intros; apply GlobalTheory.ExpSumUniq.coeff_eq_zero <;> assumption)
end _root_.GlobalTheory.T
