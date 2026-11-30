-- Prove2me | Theorems.hex_37.hex_54.Thm_MoserTardos_Inst_ev_of_firstViolated
-- name    : MoserTardos.Inst.ev_of_firstViolated
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:40:40.376892+00:00
-- url     : https://prove2.me/theorems/37544dcf-7b49-595c-90b9-5f4a31290e77
-- title:
--   Inst: ev of first Violated
-- statement:
--   The Inst construction uses the ev of first Violated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L44-L53
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L44-L53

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

theorem MoserTardos.Inst.ev_of_firstViolated {ω : ι → α} {j : Fin n} (h : I.firstViolated ω = some j) :
    I.ev j ω := by sorry
