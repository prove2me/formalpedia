-- Prove2me | Theorems.hex_13.hex_c2.Thm_MoserTardos_Inst_isDesc_of_mem
-- name    : MoserTardos.Inst.isDesc_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:41:45.796272+00:00
-- url     : https://prove2.me/theorems/13c280a4-3e4e-48e7-8613-d25518849357
-- title:
--   Inst: is Desc of mem
-- statement:
--   The Inst construction uses the is Desc of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L287-L295
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L287-L295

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

theorem MoserTardos.Inst.isDesc_of_mem {u : ℕ} (hu : I.Mem T s u) : I.IsDesc T s u s := by sorry
