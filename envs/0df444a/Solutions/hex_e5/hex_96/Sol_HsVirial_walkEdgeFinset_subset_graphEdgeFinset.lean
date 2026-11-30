-- Prove2me | solution 1 for HsVirial.walkEdgeFinset_subset_graphEdgeFinset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:18:28.496761+00:00
-- url     : https://prove2.me/submissions/4236ec2e-5050-4ef2-8ed6-303bd0639789

import Definitions.hex_e0.hex_b0.Def_NBCMatroid
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_31.hex_4c.Def_NBCGraph
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local norm_cast] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.mem_cycleEdgeFinset

set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace HsVirial
theorem _root_.solution {G : SimpleGraph V} {v : V}
    {c : G.Walk v v} :
    cycleEdgeFinset c ⊆ graphEdgeFinset G := by
  intro e he
  apply mem_graphEdgeFinset.mpr
  apply c.edges_subset_edgeSet
  simpa [cycleEdgeFinset] using he
end HsVirial
