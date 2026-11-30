-- Prove2me | Theorems.hex_08.hex_77.Thm_MoserTardos_Inst_run_spec
-- name    : MoserTardos.Inst.run_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:41:56.169289+00:00
-- url     : https://prove2.me/theorems/08773cdc-7806-416a-9e62-387e79584bc7
-- title:
--   Inst: run spec
-- statement:
--   After `r` steps, the variable `i` holds the table entry of index the number of its
--   resamplings.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L66-L99
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L66-L99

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

theorem MoserTardos.Inst.run_spec (T : ι → ℕ → α) (i : ι) : ∀ r,
    (I.run T r).cnt i = I.nres T i r + 1 ∧ (I.run T r).val i = T i (I.nres T i r)
  := by sorry
