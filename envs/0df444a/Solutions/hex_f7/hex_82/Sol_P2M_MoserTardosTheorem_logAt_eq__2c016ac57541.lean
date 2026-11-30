-- Prove2me | solution 1 for P2M_MoserTardosTheorem_logAt_eq__2c016ac57541
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:16:00.300665+00:00
-- url     : https://prove2.me/submissions/aac5a2a4-4e3f-4901-9302-9796b009d1ce

module
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main
public import Definitions.hex_fa.hex_29.Def_MoserTardosTheorem_Solution
public import Theorems.hex_4e.hex_56.Thm_MoserTardosTheorem_run_eq

set_option autoImplicit true
@[expose] public section
public section
open MoserTardosTheorem
open Finset
variable {ι α : Type*} {n : ℕ}
namespace MoserTardosTheorem
theorem _root_.solution (vbl : Fin n → Finset ι) (ev : Fin n → (ι → α) → Prop)
    (hdep : ∀ j (ω ω' : ι → α), (∀ i ∈ vbl j, ω i = ω' i) → (ev j ω ↔ ev j ω')) :
    logAt vbl ev = (inst vbl ev hdep).logAt := by
  funext T s
  unfold logAt MoserTardos.Inst.logAt
  rw [run_eq vbl ev hdep]
  rfl
end MoserTardosTheorem
