-- Prove2me | Theorems.hex_04.hex_3b.Thm_MoserTardos_Inst_logAt_of_mem
-- name    : MoserTardos.Inst.logAt_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:39:15.118721+00:00
-- url     : https://prove2.me/theorems/043b0acf-6637-4de2-80ff-9e0660a66a6b
-- title:
--   Inst: log At of mem
-- statement:
--   The Inst construction uses the log At of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L215-L221
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L215-L221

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

theorem MoserTardos.Inst.logAt_of_mem (hs : I.logAt T s = some j₀) {r : ℕ} (hr : I.Mem T s r) :
    I.logAt T r = some (I.lab T j₀ r) := by sorry
