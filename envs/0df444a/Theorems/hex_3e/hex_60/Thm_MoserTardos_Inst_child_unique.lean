-- Prove2me | Theorems.hex_3e.hex_60.Thm_MoserTardos_Inst_child_unique
-- name    : MoserTardos.Inst.child_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:43:05.414138+00:00
-- url     : https://prove2.me/theorems/3e60dc4b-7f89-4ebf-9c36-f58f3a12594c
-- title:
--   Inst: child unique
-- statement:
--   Two children of `r` with the same event coincide.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L315-L323
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L315-L323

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

theorem MoserTardos.Inst.child_unique (hs : I.logAt T s = some j₀) {r u₁ u₂ : ℕ} {k : Fin n}
    (h₁ : I.par T s u₁ = some r ∧ I.logAt T u₁ = some k)
    (h₂ : I.par T s u₂ = some r ∧ I.logAt T u₂ = some k) : u₁ = u₂ := by sorry
