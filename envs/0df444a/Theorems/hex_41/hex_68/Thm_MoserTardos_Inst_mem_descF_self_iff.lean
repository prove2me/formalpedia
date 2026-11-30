-- Prove2me | Theorems.hex_41.hex_68.Thm_MoserTardos_Inst_mem_descF_self_iff
-- name    : MoserTardos.Inst.mem_descF_self_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:39:41.395768+00:00
-- url     : https://prove2.me/theorems/4168df82-470b-434e-af4d-f22816230d06
-- title:
--   Inst: mem desc F self iff
-- statement:
--   The Inst construction uses the mem desc F self iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L311-L312
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L311-L312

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

theorem MoserTardos.Inst.mem_descF_self_iff {u : ℕ} : u ∈ I.descF T s s ↔ I.Mem T s u := by sorry
