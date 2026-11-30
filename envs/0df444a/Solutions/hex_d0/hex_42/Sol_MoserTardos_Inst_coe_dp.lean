-- Prove2me | solution 1 for MoserTardos.Inst.coe_dp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:41:13.526518+00:00
-- url     : https://prove2.me/submissions/b15f4bfd-3703-4552-8a33-fe5e0dc242f1

module
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree

set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
variable (T : ι → ℕ → α) (s : ℕ)
variable {T s}
namespace MoserTardos.Inst
theorem _root_.solution {r : ℕ} (h : I.Mem T s r) : (I.dp T s r : WithBot ℕ) = I.wd T s r := by
  obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.1 h
  unfold dp
  rw [← hm]
  rfl
end MoserTardos.Inst
