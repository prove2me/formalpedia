-- Prove2me | solution 1 for HsVirial.hardSphereTreeEdgeFinset_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:43:28.714917+00:00
-- url     : https://prove2.me/submissions/b12bbdb1-22f6-4750-92ef-ac6f09d85969

import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Definitions.hex_74.hex_a0.Def_HardSphereTreeEdges
import Theorems.hex_3a.hex_89.Thm_HsVirial_graphEdgeFinset_fromEdgeSet
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset



set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    graphEdgeFinset (hardSphereTreeGraph T) = T := by
  classical
  have hground : (T : Set (Sym2 (Fin k))) ⊆
      (completeGraph (Fin k)).edgeSet := by
    intro e he
    exact mem_graphEdgeFinset.mp
      ((Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) he)
  unfold hardSphereTreeGraph
  exact graphEdgeFinset_fromEdgeSet hground
end HsVirial
