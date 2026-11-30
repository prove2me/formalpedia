-- Prove2me | solution 1 for PI.HookSteps.Cap.capelli_absolute_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:35:09.394103+00:00
-- url     : https://prove2.me/submissions/06d593e1-23c6-4c1e-a6a0-4a8f815256ff

import Definitions.hex_7c.hex_36.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HookLengthBound_CapelliAbs
import Definitions.hex_4b.hex_f1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HookLengthBound_CapelliMain
import Theorems.hex_4f.hex_2d.Thm_PI_HookSteps_Cap_D_succ
import Theorems.hex_be.hex_2b.Thm_PI_HookSteps_Cap_alt_first
import Theorems.hex_e8.hex_0f.Thm_PI_HookSteps_Cap_alt_contract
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
theorem _root_.solution : CapAbsMain := by
  unfold CapAbsMain
  intro 𝒰 _ I S _ _ _ x d hxx hdx k
  induction k with
  | zero =>
    intro r g
    simp only [Lw, Pn, xw, dw]
    simp
  | succ k ih =>
    intro r g
    have h1 := alt_first (fun a => Eop x d a (g 0) + if a = g 0 then (k : 𝒰) else 0)
      (fun w' => Lw x d w' (fun i => g i.succ) - Pn x d w' (fun i => g i.succ)) r
      (fun r' => ih r' (fun i => g i.succ))
    have h2 := alt_contract (fun w' => Pn x d w' (fun i => g i.succ)) r (g 0)
    calc _ = ∑ σ : Equiv.Perm (Fin (k + 1)), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) •
            ((Eop x d (r (σ 0)) (g 0) + if r (σ 0) = g 0 then (k : 𝒰) else 0) *
              (Lw x d (fun i => r (σ i.succ)) (fun i => g i.succ) -
                Pn x d (fun i => r (σ i.succ)) (fun i => g i.succ))) +
          ∑ σ : Equiv.Perm (Fin (k + 1)), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) •
            ((k : ℕ) • (if r (σ 0) = g 0 then Pn x d (fun i => r (σ i.succ)) (fun i => g i.succ)
                else 0) +
              ∑ j : Fin k, if r (σ j.succ) = g 0 then
                Pn x d (Function.update (fun i => r (σ i.succ)) j (r (σ 0))) (fun i => g i.succ)
                else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [← smul_add, D_succ x d hxx hdx, add_assoc]
      _ = 0 + 0 := congrArg₂ (· + ·) h1 h2
      _ = 0 := add_zero 0
end PI.HookSteps.Cap
