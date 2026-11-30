-- Prove2me | solution 1 for PI.HookSteps.Cap.Pn_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:16:43.56121+00:00
-- url     : https://prove2.me/submissions/48f1085c-7939-485e-bd97-cd2ed0f827d1

import Definitions.hex_7c.hex_36.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HookLengthBound_CapelliAbs
import Definitions.hex_4b.hex_f1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HookLengthBound_CapelliMain
import Theorems.hex_56.hex_06.Thm_PI_HookSteps_Cap_E_Pn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.HookSteps PI.HookSteps.Cap
open Finset
variable {𝒰 : Type} [Ring 𝒰] {I S : Type} [DecidableEq I] [Fintype S] [DecidableEq S]
namespace PI.HookSteps.Cap
theorem _root_.solution (x d : I → S → 𝒰) (hxx : ∀ a s b t, x a s * x b t = x b t * x a s)
    (hdx : ∀ a s b t, d b t * x a s = x a s * d b t + if a = b ∧ s = t then 1 else 0)
    {k : ℕ} (w g : Fin (k + 1) → I) :
    Pn x d w g = Eop x d (w 0) (g 0) * Pn x d (fun i => w i.succ) (fun i => g i.succ) -
      ∑ j : Fin k, if w j.succ = g 0 then
        Pn x d (Function.update (fun i => w i.succ) j (w 0)) (fun i => g i.succ) else 0 := by
  have h := E_Pn x d hxx hdx (fun i => w i.succ) (fun i => g i.succ) (w 0) (g 0)
  have hw : (Fin.cons (w 0) (fun i => w i.succ) : Fin (k + 1) → I) = w := Fin.cons_self_tail w
  have hg : (Fin.cons (g 0) (fun i => g i.succ) : Fin (k + 1) → I) = g := Fin.cons_self_tail g
  rw [hw, hg] at h
  rw [h]
  abel
end PI.HookSteps.Cap
