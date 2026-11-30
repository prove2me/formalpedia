-- Prove2me | solution 1 for GraphBlocks.blockCutGraph_not_adj_inl_inl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:49:09.531306+00:00
-- url     : https://prove2.me/submissions/5cb1f0c3-3b81-407d-8bcf-1c8e70efd61c

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_7c.hex_11.Thm_BrooksTheorem_Aux_mem_nb
public import Theorems.hex_6b.hex_f3.Thm_BrooksTheorem_Aux_restr_adj
attribute [local simp] BrooksTheorem.Aux.mem_nb
attribute [local simp] BrooksTheorem.Aux.restr_adj



set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
namespace GraphBlocks
theorem _root_.solution (B B' : {B : Set V // IsBlock G B}) :
    ¬ (blockCutGraph G).Adj (Sum.inl B) (Sum.inl B') := by
  simp [blockCutGraph, fromRel_adj]
end GraphBlocks
