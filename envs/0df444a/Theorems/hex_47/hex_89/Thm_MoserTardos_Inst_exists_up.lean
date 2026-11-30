-- Prove2me | Theorems.hex_47.hex_89.Thm_MoserTardos_Inst_exists_up
-- name    : MoserTardos.Inst.exists_up
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:40:30.693406+00:00
-- url     : https://prove2.me/theorems/4789a2f7-26da-4124-ba27-1780f219b59e
-- title:
--   Inst: exists up
-- statement:
--   Every step of the tree other than `s` sits below a later step of the tree, one level up.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L185-L208
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L185-L208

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

theorem MoserTardos.Inst.exists_up {r : ℕ} (hr : I.Mem T s r) (hrs : r ≠ s) :
    ∃ u, r < u ∧ u ≤ s ∧ I.Adj (I.logAt T r) (I.logAt T u) ∧ I.Mem T s u ∧
      I.dp T s r = I.dp T s u + 1 := by sorry
