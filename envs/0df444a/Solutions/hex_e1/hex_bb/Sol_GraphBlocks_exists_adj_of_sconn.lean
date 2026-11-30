-- Prove2me | solution 1 for GraphBlocks.exists_adj_of_sconn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:42:51.783435+00:00
-- url     : https://prove2.me/submissions/e1ad1c9f-8754-48f7-9d38-4b0774a76d48

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_9d.hex_aa.Thm_ErdosRubinTaylor_SConn_rtg


set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
variable {G}
namespace GraphBlocks
theorem _root_.solution {S : Set V} (hS : SConn G S) {v a : V} (hv : v ∈ S) (ha : a ∈ S)
    (hav : a ≠ v) : ∃ c ∈ S, G.Adj v c := by
  rcases (hS.rtg hv ha).cases_head with h | ⟨c, hc, -⟩
  · exact absurd h hav.symm
  · exact ⟨c, hc.2.1, hc.2.2⟩
end GraphBlocks
