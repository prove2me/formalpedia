-- Prove2me | Theorems.hex_39.hex_a8.Thm_MoserTardos_Inst_wd_self
-- name    : MoserTardos.Inst.wd_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:40:05.700344+00:00
-- url     : https://prove2.me/theorems/39a874a8-6a72-4384-9c3e-e37a27fefc27
-- title:
--   Inst: wd self
-- statement:
--   The Inst construction uses the wd self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L127-L128
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L127-L128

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

theorem MoserTardos.Inst.wd_self : I.wd T s s = 0 := by sorry
