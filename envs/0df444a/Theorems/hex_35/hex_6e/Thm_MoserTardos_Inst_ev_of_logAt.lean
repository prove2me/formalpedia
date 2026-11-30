-- Prove2me | Theorems.hex_35.hex_6e.Thm_MoserTardos_Inst_ev_of_logAt
-- name    : MoserTardos.Inst.ev_of_logAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:41:29.626126+00:00
-- url     : https://prove2.me/theorems/356eebae-ab52-49a7-a5e9-15412ce348b8
-- title:
--   Inst: ev of log At
-- statement:
--   The Inst construction uses the ev of log At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L55-L57
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L55-L57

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

theorem MoserTardos.Inst.ev_of_logAt {T : ι → ℕ → α} {r : ℕ} {j : Fin n} (h : I.logAt T r = some j) :
    I.ev j (I.run T r).val := by sorry
