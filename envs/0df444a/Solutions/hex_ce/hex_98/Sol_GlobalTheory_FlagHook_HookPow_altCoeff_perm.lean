-- Prove2me | solution 1 for GlobalTheory.FlagHook.HookPow.altCoeff_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:42:13.021012+00:00
-- url     : https://prove2.me/submissions/eb8ac525-7ba3-4e0c-a901-03c1dac1a1d0

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_9b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagHook GlobalTheory.FlagHook.HookPow
namespace GlobalTheory.FlagHook.HookPow
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (n : ι → Fin N → ℕ)
    (π : ι → Equiv.Perm (Fin N)) (P : MvPolynomial (ι × Fin N) ℝ) :
    altCoeff (fun t c => n t (π t c)) P =
      (∏ t, ((Equiv.Perm.sign (π t) : ℤ) : ℝ)) * altCoeff n P := by
  unfold altCoeff
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun σ => ?_
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  simp only [Equiv.coe_mulLeft, Pi.mul_apply, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (π t)) with h | h <;> simp [h]
end GlobalTheory.FlagHook.HookPow
