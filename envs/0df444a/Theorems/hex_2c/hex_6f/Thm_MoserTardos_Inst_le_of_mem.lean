-- Prove2me | Theorems.hex_2c.hex_6f.Thm_MoserTardos_Inst_le_of_mem
-- name    : MoserTardos.Inst.le_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:39:45.20937+00:00
-- url     : https://prove2.me/theorems/2c6f08f7-a1aa-4131-a713-ff902cb4f4c3
-- title:
--   Inst: le of mem
-- statement:
--   The Inst construction uses the le of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L154-L158
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L154-L158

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

theorem MoserTardos.Inst.le_of_mem {r : ℕ} (h : I.Mem T s r) : r ≤ s := by sorry
