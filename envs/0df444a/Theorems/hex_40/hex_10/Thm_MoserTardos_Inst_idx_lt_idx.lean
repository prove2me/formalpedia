-- Prove2me | Theorems.hex_40.hex_10.Thm_MoserTardos_Inst_idx_lt_idx
-- name    : MoserTardos.Inst.idx_lt_idx
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:38:43.247457+00:00
-- url     : https://prove2.me/theorems/401042ff-d3dc-46d2-bc15-6d2e0aec4697
-- title:
--   Inst: idx lt idx
-- statement:
--   The Inst construction uses the idx lt idx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/WitnessTree.lean#L92-L100
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/WitnessTree.lean#L92-L100

module
public import Definitions.hex_aa.hex_d4.Def_MoserTardos_GaltonWatson
public import Definitions.hex_0e.hex_7a.Def_MoserTardos_Indep
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)

theorem MoserTardos.Inst.idx_lt_idx {V : Finset (Fin n × ℕ)} {v w : Fin n × ℕ} (hw : w ∈ V) (hvw : v.2 < w.2)
    {i : ι} (hi : i ∈ I.vbl w.1) : I.idx V w i < I.idx V v i := by sorry
