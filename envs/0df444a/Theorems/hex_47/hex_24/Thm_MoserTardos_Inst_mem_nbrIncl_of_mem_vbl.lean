-- Prove2me | Theorems.hex_47.hex_24.Thm_MoserTardos_Inst_mem_nbrIncl_of_mem_vbl
-- name    : MoserTardos.Inst.mem_nbrIncl_of_mem_vbl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:37:53.715003+00:00
-- url     : https://prove2.me/theorems/472419cc-2c14-559c-9624-f273c8aa217f
-- title:
--   Inst: mem nbr Incl of mem vbl
-- statement:
--   The Inst construction uses the mem nbr Incl of mem vbl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/WitnessTree.lean#L36-L41
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/WitnessTree.lean#L36-L41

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

theorem MoserTardos.Inst.mem_nbrIncl_of_mem_vbl {x y : Fin n} {i : ι} (hx : i ∈ I.vbl x) (hy : i ∈ I.vbl y) :
    x ∈ I.nbrIncl y := by sorry
