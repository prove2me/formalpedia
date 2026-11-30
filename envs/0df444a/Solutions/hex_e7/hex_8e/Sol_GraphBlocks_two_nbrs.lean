-- Prove2me | solution 1 for GraphBlocks.two_nbrs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:03:27.046128+00:00
-- url     : https://prove2.me/submissions/79363ce4-5e64-461f-b3bf-c3d56726ff91

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_92.hex_ac.Thm_GraphBlocks_isNonseparable_iff
public import Theorems.hex_9f.hex_f8.Thm_GraphBlocks_IsNonseparable_sconn
public import Theorems.hex_e1.hex_bb.Thm_GraphBlocks_exists_adj_of_sconn
public import Theorems.hex_50.hex_33.Thm_ErdosRubinTaylor_exists_third


set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
variable {G}
namespace GraphBlocks
theorem _root_.solution [Finite V] {S : Set V} (hS : IsNonseparable G S) (h3 : 3 ≤ S.ncard) {s : V}
    (hs : s ∈ S) : ∃ u ∈ S, ∃ u' ∈ S, u ≠ u' ∧ G.Adj s u ∧ G.Adj s u' := by
  obtain ⟨w, hw, hws, -⟩ := exists_third h3 s s
  obtain ⟨u, huS, hsu⟩ := exists_adj_of_sconn hS.sconn hs hw hws
  obtain ⟨w', hw', hw's, hw'u⟩ := exists_third h3 s u
  have hSu := (isNonseparable_iff.1 hS).2 u huS h3
  obtain ⟨u', hu', hsu'⟩ := exists_adj_of_sconn hSu ⟨hs, (G.ne_of_adj hsu)⟩ ⟨hw', hw'u⟩ hw's
  exact ⟨u, huS, u', hu'.1, fun h => hu'.2 h.symm, hsu, hsu'⟩
end GraphBlocks
