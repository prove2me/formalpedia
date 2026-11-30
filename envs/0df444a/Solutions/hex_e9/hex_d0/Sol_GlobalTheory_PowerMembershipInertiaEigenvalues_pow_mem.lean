-- Prove2me | solution 1 for GlobalTheory.PowerMembershipInertiaEigenvalues.pow_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:30:36.106516+00:00
-- url     : https://prove2.me/submissions/c6af12dc-c8eb-47ef-9eed-80f9622673ac

import Mathlib
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsBisBis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PowerMembershipInertiaEigenvalues
namespace GlobalTheory.PowerMembershipInertiaEigenvalues
theorem _root_.solution {k U : Type} [Field k] [AddCommGroup U] [Module k U] (T : Module.End k U)
    (Q : Submodule k U) (hT : ∀ y ∈ Q, (T : U → U) y ∈ Q) (n : ℕ) :
    ∀ y ∈ Q, ((T ^ n : Module.End k U) : U → U) y ∈ Q := by
  induction n with
  | zero => intro y hy; simpa using hy
  | succ n ih =>
    intro y hy
    rw [pow_succ, Module.End.mul_apply]
    exact ih _ (hT y hy)
end GlobalTheory.PowerMembershipInertiaEigenvalues
