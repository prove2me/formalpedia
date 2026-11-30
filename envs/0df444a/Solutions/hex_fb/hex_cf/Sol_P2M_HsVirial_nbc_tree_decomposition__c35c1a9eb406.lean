-- Prove2me | solution 1 for P2M_HsVirial_nbc_tree_decomposition__c35c1a9eb406
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:37:40.094381+00:00
-- url     : https://prove2.me/submissions/628e2c5d-3628-4dd2-84cd-64264d056dbd

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Theorems.hex_38.hex_1b.Thm_HsVirial_graphNBCTreeSubsets_subset_treeUniverse
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.graphicMatroid_ground
attribute [local simp] HsVirial.mem_cycleEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset



set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder (Sym2 V)]
open Classical
namespace HsVirial
theorem _root_.solution (x : Sym2 V → Bool) :
    (if (overlapGraph x).Connected then NBC (overlapGraph x) else 0) =
      ∑ T ∈ treeUniverse,
        if T ∈ graphNBCTreeSubsets (overlapGraph x) then 1 else 0 := by
  classical
  by_cases hG : (overlapGraph x).Connected
  · rw [if_pos hG, NBC]
    have hsubset : graphNBCTreeSubsets (overlapGraph x) ⊆ treeUniverse := by
      intro T hT
      exact graphNBCTreeSubsets_subset_treeUniverse hT
    exact Finset.card_eq_sum_ite hsubset
  · have hzero : graphNBCTreeSubsets (overlapGraph x) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro T hT
      have hT' := Finset.mem_filter.mp hT
      have hle : SimpleGraph.fromEdgeSet (T : Set (Sym2 V)) ≤ overlapGraph x := by
        apply (SimpleGraph.fromEdgeSet_le (overlapGraph x)).mpr
        intro e he
        exact (hT'.2).1.1 he.1
      exact hG ((hT'.2).2.1.mono hle)
    rw [NBC, hzero]
    simp
end HsVirial
