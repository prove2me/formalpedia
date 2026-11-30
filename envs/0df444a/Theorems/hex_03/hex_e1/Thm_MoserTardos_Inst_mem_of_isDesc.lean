-- Prove2me | Theorems.hex_03.hex_e1.Thm_MoserTardos_Inst_mem_of_isDesc
-- name    : MoserTardos.Inst.mem_of_isDesc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:40:22.901122+00:00
-- url     : https://prove2.me/theorems/03e14327-a476-59db-a9b3-375f441a150a
-- title:
--   Inst: mem of is Desc
-- statement:
--   The Inst construction uses the mem of is Desc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L282-L285
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L282-L285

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

theorem MoserTardos.Inst.mem_of_isDesc {u r : ℕ} (h : I.IsDesc T s u r) (hr : I.Mem T s r) : I.Mem T s u := by sorry
