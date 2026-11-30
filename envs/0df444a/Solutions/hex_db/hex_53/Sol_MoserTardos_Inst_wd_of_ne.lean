-- Prove2me | solution 1 for MoserTardos.Inst.wd_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:39:19.591489+00:00
-- url     : https://prove2.me/submissions/a4ffe1c0-da21-4ded-9711-beb63623f279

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
open Classical
namespace MoserTardos.Inst
theorem _root_.solution {r : ℕ} (h : r ≠ s) : I.wd T s r = (Ioc r s).sup fun u =>
    (if I.Adj (I.logAt T r) (I.logAt T u) then I.wd T s u + 1 else ⊥ : WithBot ℕ) := by
  rw [wd, if_neg h]
  exact Finset.sup_attach (Ioc r s) fun u =>
    (if I.Adj (I.logAt T r) (I.logAt T u) then I.wd T s u + 1 else ⊥ : WithBot ℕ)
end MoserTardos.Inst
