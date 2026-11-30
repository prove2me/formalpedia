-- Prove2me | solution 1 for MoserTardos.Inst.logAt_succ_eq_none
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:55:13.893939+00:00
-- url     : https://prove2.me/submissions/77e8bce3-2963-4e69-b8e1-6c35452b5bbb

module
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main

set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
variable [Fintype ι] [Fintype α] {P : ι → α → ℝ} {x : Fin n → ℝ}
namespace MoserTardos.Inst
theorem _root_.solution {T : ι → ℕ → α} {r : ℕ} (h : I.logAt T r = none) :
    I.logAt T (r + 1) = none := by
  have : I.run T (r + 1) = I.run T r := by
    show I.step T (I.run T r) = I.run T r
    unfold step
    rw [show I.firstViolated (I.run T r).val = none from h]
  unfold logAt
  rw [this]
  exact h
end MoserTardos.Inst
