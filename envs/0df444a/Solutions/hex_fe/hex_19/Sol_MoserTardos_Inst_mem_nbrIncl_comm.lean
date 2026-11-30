-- Prove2me | solution 1 for MoserTardos.Inst.mem_nbrIncl_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:59:34.03862+00:00
-- url     : https://prove2.me/submissions/d6b90f63-004e-479a-be9d-734380d8a8f7

module
public import Definitions.hex_aa.hex_d4.Def_MoserTardos_GaltonWatson
public import Definitions.hex_0e.hex_7a.Def_MoserTardos_Indep
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
public import Theorems.hex_90.hex_f8.Thm_MoserTardos_Inst_mem_nbr


set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
namespace MoserTardos.Inst
theorem _root_.solution {x y : Fin n} : x ∈ I.nbrIncl y → y ∈ I.nbrIncl x := by
  unfold nbrIncl
  intro h
  rcases mem_insert.1 h with h | h
  · exact h ▸ mem_insert_self _ _
  · obtain ⟨hne, hd⟩ := I.mem_nbr.1 h
    exact mem_insert_of_mem (I.mem_nbr.2 ⟨Ne.symm hne, fun h' => hd h'.symm⟩)
end MoserTardos.Inst
