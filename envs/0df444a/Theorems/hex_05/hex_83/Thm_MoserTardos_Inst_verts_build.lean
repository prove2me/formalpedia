-- Prove2me | Theorems.hex_05.hex_83.Thm_MoserTardos_Inst_verts_build
-- name    : MoserTardos.Inst.verts_build
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:44:58.345843+00:00
-- url     : https://prove2.me/theorems/058326b6-679e-41f5-85aa-27365fcdeb5d
-- title:
--   Inst: verts build
-- statement:
--   The vertices of the typed witness tree are the steps of the tree below `r`, with their events
--   and depths.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L410-L451
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L410-L451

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

theorem MoserTardos.Inst.verts_build (hs : I.logAt T s = some j₀) :
    ∀ (d r : ℕ) (a : Fin n), I.Mem T s r → I.logAt T r = some a → r ≤ d →
      I.verts (d + 1) a (I.build T s d r a) (I.dp T s r) =
        (I.descF T s r).val.map fun u => (I.lab T j₀ u, I.dp T s u)
  := by sorry
