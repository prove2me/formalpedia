-- Prove2me | Theorems.hex_33.hex_40.Thm_MoserTardos_Inst_descF_eq
-- name    : MoserTardos.Inst.descF_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:44:49.570468+00:00
-- url     : https://prove2.me/theorems/334037ef-2236-472c-9f02-2161263a35fc
-- title:
--   Inst: desc F eq
-- statement:
--   The descendants of `r`: `r` and the descendants of its children, one for each neighbouring
--   event.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L328-L394
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L328-L394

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
variable {j₀ : Fin n}
open Classical

theorem MoserTardos.Inst.descF_eq (hs : I.logAt T s = some j₀) {r : ℕ} {a : Fin n} (hr : I.Mem T s r)
    (ha : I.logAt T r = some a) :
    (I.descF T s r).val = r ::ₘ (univ : Finset (I.nbrIncl a)).val.bind fun k =>
      if h : ∃ u, I.par T s u = some r ∧ I.logAt T u = some k.1 then
        (I.descF T s (Nat.find h)).val else 0 := by sorry
