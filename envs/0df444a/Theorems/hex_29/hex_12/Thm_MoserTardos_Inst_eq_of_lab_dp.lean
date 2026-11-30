-- Prove2me | Theorems.hex_29.hex_12.Thm_MoserTardos_Inst_eq_of_lab_dp
-- name    : MoserTardos.Inst.eq_of_lab_dp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:39:51.242949+00:00
-- url     : https://prove2.me/theorems/29127ee0-36a0-4943-a2c2-ce7035e70669
-- title:
--   Inst: eq of lab dp
-- statement:
--   The (event, depth) pair determines a step of the tree.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L242-L246
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L242-L246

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

theorem MoserTardos.Inst.eq_of_lab_dp (hs : I.logAt T s = some j₀) {r u : ℕ} (hr : I.Mem T s r)
    (hu : I.Mem T s u) (hl : I.lab T j₀ r = I.lab T j₀ u) (hd : I.dp T s r = I.dp T s u) :
    r = u := by sorry
