-- Prove2me | solution 1 for P2M_GlobalTheory_FlagHook_HookPow_hookFl_pw_mul__56ebb021f7e0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:14:15.284814+00:00
-- url     : https://prove2.me/submissions/cd083b07-9c8d-49b8-9cb6-b2e0bbcbebde

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_9b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSum
import Theorems.hex_4b.hex_4f.Thm_GlobalTheory_FlagHook_HookPow_altCoeff_hook_pw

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
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (τ : ι) (k : ℕ)
    (G : MvPolynomial (ι × Fin N) ℝ) (h1 : 1 ≤ k) (hk : k ≤ N) :
    hookFl τ k (pw N τ k * G) = degFl ι N G := by
  unfold hookFl
  rw [Finset.sum_congr rfl (g := fun _ => degFl ι N G)]
  · have : (k : ℝ) ≠ 0 := by positivity
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  · intro r hr
    rw [altCoeff_hook_pw τ k r (Finset.mem_range.mp hr) hk, ← mul_assoc, ← mul_pow]
    simp
end GlobalTheory.FlagHook.HookPow
