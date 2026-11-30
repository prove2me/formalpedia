-- Prove2me | solution 1 for Erdos1007.Standalone.Mathlib.InlineErdos1007.completeBipartiteGraph_three_three_edgeSet_ncard
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T06:54:57.768848+00:00
-- url     : https://prove2.me/submissions/7efca856-0b60-4d8b-ae6c-d07050e1d178

module
public import Definitions.hex_80.hex_92.Def_Erdos1007_Standalone_Mathlib_InlineErdos1007
public import Definitions.hex_68.hex_04.Def_Erdos1007_Combinatorics_SimpleGraph_FiveVertices
public import Definitions.hex_de.hex_1d.Def_Erdos1007_Combinatorics_SimpleGraph_NineEdges
public import Definitions.hex_66.hex_bf.Def_Erdos1007_Combinatorics_SimpleGraph_SixVertices
public import Definitions.hex_ac.hex_4a.Def_Erdos1007_Geometry_CompleteBipartite
public import Definitions.hex_29.hex_60.Def_Erdos1007_Geometry_CompleteBipartiteLowerBound
public import Definitions.hex_2f.hex_b2.Def_Erdos1007_Geometry_CompleteMinusEdge
public import Definitions.hex_3a.hex_27.Def_Erdos1007_Geometry_FinLe
public import Definitions.hex_dd.hex_70.Def_Erdos1007_Geometry_LowDegree
public import Definitions.hex_33.hex_84.Def_Erdos1007_Geometry_Prism
public import Definitions.hex_f4.hex_c9.Def_Erdos1007_Geometry_UnitDistanceComap
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Cast.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Basic
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Definitions.hex_8e.hex_7e.Def_Erdos1007_Standalone_Mathlib_InlineErdos1007Proof

set_option autoImplicit false
@[expose] public section
public section
open Erdos1007 Erdos1007.Standalone Erdos1007.Standalone.Mathlib Erdos1007.Standalone.Mathlib.InlineErdos1007
open SimpleGraph
namespace Erdos1007.Standalone.Mathlib.InlineErdos1007
theorem _root_.solution :
    (completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet.ncard = 9 := by
  rw [← ENat.natCast_inj,
    Set.coe_ncard_eq_encard (completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet,
    encard_edgeSet_completeBipartiteGraph]
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  rw [← Nat.cast_mul]
end Erdos1007.Standalone.Mathlib.InlineErdos1007
