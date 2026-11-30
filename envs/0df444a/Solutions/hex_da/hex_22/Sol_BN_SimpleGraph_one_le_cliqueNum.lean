-- Prove2me | solution 1 for BN.SimpleGraph.one_le_cliqueNum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:28:12.419054+00:00
-- url     : https://prove2.me/submissions/645d2656-7fe7-49ab-8b88-bf34ef7f254b

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Real.Basic
import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph

set_option autoImplicit true
open BN
variable {V : Type*}
open BN.SimpleGraph
variable [Finite V]
namespace BN.SimpleGraph
theorem _root_.solution (G : SimpleGraph V) [Nonempty V] :
    1 ≤ G.cliqueNum := by
  classical
  let v : V := Classical.choice inferInstance
  have hc : G.IsClique (↑({v} : Finset V) : Set V) :=
    by simp
  simpa using hc.card_le_cliqueNum
end BN.SimpleGraph
