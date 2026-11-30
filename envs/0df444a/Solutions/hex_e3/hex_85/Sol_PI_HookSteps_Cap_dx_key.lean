-- Prove2me | solution 1 for PI.HookSteps.Cap.dx_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:43:42.485402+00:00
-- url     : https://prove2.me/submissions/1f9f887a-5528-4a7b-83e4-9a4df0be58e3

import Definitions.hex_ad.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HookLengthBound_CapelliDefs
import Definitions.hex_7c.hex_36.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HookLengthBound_CapelliAbs
import Theorems.hex_ea.hex_34.Thm_PI_HookSteps_Cap_xw_succ
import Theorems.hex_24.hex_0e.Thm_PI_HookSteps_Cap_xw_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
noncomputable section
open PI PI.HookSteps PI.HookSteps.Cap
open Finset
variable {𝒰 : Type} [Ring 𝒰] {I S : Type} [DecidableEq I] [Fintype S] [DecidableEq S]
namespace PI.HookSteps.Cap
theorem _root_.solution (x d : I → S → 𝒰) (hxx : ∀ a s b t, x a s * x b t = x b t * x a s)
    (hdx : ∀ a s b t, d b t * x a s = x a s * d b t + if a = b ∧ s = t then 1 else 0) :
    ∀ (k : ℕ) (r : Fin k → I) (s : Fin k → S) (a b : I) (t : S),
      x a t * (d b t * xw x r s) = x a t * xw x r s * d b t +
        ∑ j, if r j = b ∧ s j = t then xw x (Function.update r j a) s else 0 := by
  intro k
  induction k with
  | zero =>
    intro r s a b t
    simp [xw_zero]
  | succ k ih =>
    intro r s a b t
    have h1 : xw x (Function.update r 0 a) s =
        x a (s 0) * xw x (fun i => r i.succ) (fun i => s i.succ) := by
      have hf : (fun i : Fin k => Function.update r 0 a i.succ) = fun i => r i.succ :=
        funext fun i => by rw [Function.update_apply, if_neg (Fin.succ_ne_zero i)]
      rw [xw_succ, hf, Function.update_apply, if_pos rfl]
    have h2 : ∀ j : Fin k, xw x (Function.update r j.succ a) s =
        x (r 0) (s 0) * xw x (Function.update (fun i => r i.succ) j a) (fun i => s i.succ) := by
      intro j
      have hf : (fun i : Fin k => Function.update r j.succ a i.succ) =
          Function.update (fun i => r i.succ) j a :=
        Function.update_comp_eq_of_injective r (Fin.succ_injective k) j a
      rw [xw_succ, hf, Function.update_apply, if_neg (Fin.succ_ne_zero j).symm]
    have key : x a t * (x (r 0) (s 0) * (d b t * xw x (fun i => r i.succ) (fun i => s i.succ))) =
        x (r 0) (s 0) * (x a t * xw x (fun i => r i.succ) (fun i => s i.succ) * d b t) +
        ∑ j : Fin k, if r j.succ = b ∧ s j.succ = t then
          xw x (Function.update r j.succ a) s else 0 := by
      rw [← mul_assoc, hxx a t (r 0) (s 0), mul_assoc (x (r 0) (s 0)) (x a t), ih, mul_add,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h2 j, mul_ite, mul_zero]
    have c0 : x a t * ((if r 0 = b ∧ s 0 = t then (1 : 𝒰) else 0) *
        xw x (fun i => r i.succ) (fun i => s i.succ)) =
        if r 0 = b ∧ s 0 = t then xw x (Function.update r 0 a) s else 0 := by
      split_ifs with h
      · rw [h1, h.2, one_mul]
      · rw [zero_mul, mul_zero]
    have m : x (r 0) (s 0) * (x a t * xw x (fun i => r i.succ) (fun i => s i.succ) * d b t) =
        x a t * (x (r 0) (s 0) * xw x (fun i => r i.succ) (fun i => s i.succ)) * d b t := by
      simp only [mul_assoc]
      rw [← mul_assoc, hxx (r 0) (s 0) a t, mul_assoc]
    rw [xw_succ x r s, Fin.sum_univ_succ, ← c0, ← mul_assoc (d b t), hdx (r 0) (s 0) b t,
      add_mul, mul_add, mul_assoc (x (r 0) (s 0)) (d b t), key, m]
    abel
end PI.HookSteps.Cap
