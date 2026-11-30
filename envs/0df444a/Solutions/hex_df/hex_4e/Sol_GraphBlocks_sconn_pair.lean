-- Prove2me | solution 1 for GraphBlocks.sconn_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:50:59.917671+00:00
-- url     : https://prove2.me/submissions/175226ea-271d-4324-b7ac-6e5e941ea6bd

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_0a.hex_e9.Thm_ErdosRubinTaylor_sconn_of_hub


set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
variable {G}
namespace GraphBlocks
theorem _root_.solution {a b : V} (h : G.Adj a b) : SConn G {a, b} :=
  sconn_of_hub (Set.mem_insert a _) fun v hv => by
    rcases hv with rfl | rfl
    · exact .refl
    · exact .single ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _ rfl, h⟩
end GraphBlocks
