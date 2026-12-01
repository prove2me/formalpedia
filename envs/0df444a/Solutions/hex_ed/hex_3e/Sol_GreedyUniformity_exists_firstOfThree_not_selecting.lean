-- Prove2me | solution 1 for GreedyUniformity.exists_firstOfThree_not_selecting
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:00:09.491653+00:00
-- url     : https://prove2.me/submissions/817b64b4-3f76-4871-afd4-e8e6d3b55a96

module
public import Definitions.hex_08.hex_0c.Def_GreedyUniformity_Marginal
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Definitions.hex_5d.hex_71.Def_GreedyUniformity_MultiLeaf
public import Theorems.hex_2c.hex_2f.Thm_GreedyUniformity_greedyOutput_maximal
public import Theorems.hex_ff.hex_02.Thm_GreedyUniformity_greedyScan_subset
public import Theorems.hex_74.hex_52.Thm_GreedyUniformity_mem_firstOfThreeOrders_iff
public import Theorems.hex_2e.hex_2f.Thm_GreedyUniformity_mem_maximalIndependentSetsContaining_iff
public import Theorems.hex_da.hex_ad.Thm_GreedyUniformity_mem_maximalIndependentSetsExcluding_iff
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
public import Theorems.hex_39.hex_e1.Thm_GreedyUniformity_mem_pendantLeaves_iff
public import Theorems.hex_d1.hex_ab.Thm_GreedyUniformity_precedes_append_of_mem
public import Theorems.hex_3d.hex_3c.Thm_GreedyUniformity_precedes_idxOf_lt
attribute [local simp] GreedyUniformity.mem_maximalIndependentSetsContaining_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSetsExcluding_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff



set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
namespace GreedyUniformity
theorem _root_.solution
    {y z x₁ x₂ : V} (hyz : G.Adj y z)
    (hx₁ : x₁ ∈ pendantLeaves G y z)
    (hx₂ : x₂ ∈ pendantLeaves G y z) :
    ∃ l ∈ firstOfThreeOrders y x₁ x₂, l ∉ ordersSelecting G y := by
  classical
  let R : Finset V := (Finset.univ.erase z).erase y
  let l : List V := z :: y :: R.toList
  have hzy : z ≠ y := hyz.ne.symm
  have hx₁z : x₁ ≠ z := (mem_pendantLeaves_iff G).1 hx₁ |>.1
  have hx₂z : x₂ ≠ z := (mem_pendantLeaves_iff G).1 hx₂ |>.1
  have hyx₁ : y ≠ x₁ := ((mem_pendantLeaves_iff G).1 hx₁ |>.2).ne
  have hyx₂ : y ≠ x₂ := ((mem_pendantLeaves_iff G).1 hx₂ |>.2).ne
  have hx₁y : x₁ ≠ y := hyx₁.symm
  have hx₂y : x₂ ≠ y := hyx₂.symm
  have hRnodup : R.toList.Nodup := Finset.nodup_toList _
  have hzR : z ∉ R.toList := by
    simp [R]
  have hyR : y ∉ R.toList := by
    simp [R]
  have hnodup : l.Nodup := by
    simp [l, hzy, hzR, hyR, hRnodup]
  have horder : IsVertexOrder l := by
    unfold IsVertexOrder
    apply (List.perm_ext_iff_of_nodup hnodup (Finset.nodup_toList _)).2
    intro w
    simp [l, R]
    tauto
  have hx₁R : x₁ ∈ R.toList := by
    simp [R, hx₁z, hx₁y]
  have hx₂R : x₂ ∈ R.toList := by
    simp [R, hx₂z, hx₂y]
  have hp₁ : Precedes l y x₁ := by
    change Precedes ([z, y] ++ R.toList) y x₁
    exact precedes_append_of_mem (by simp) hx₁R
  have hp₂ : Precedes l y x₂ := by
    change Precedes ([z, y] ++ R.toList) y x₂
    exact precedes_append_of_mem (by simp) hx₂R
  have hfirst : l ∈ firstOfThreeOrders y x₁ x₂ := by
    apply (mem_firstOfThreeOrders_iff).2
    exact ⟨horder,
      precedes_idxOf_lt hnodup hp₁,
      precedes_idxOf_lt hnodup hp₂⟩
  have hzout : z ∈ greedyOutput G l := by
    classical
    letI : DecidableRel G.Adj := Classical.decRel _
    have hzstep : z ∈ greedyStep G (∅ : Finset V) z := by
      simp [greedyStep]
    have hzlist : z ∈ greedyList G l := by
      change z ∈ greedyScan G ∅ (z :: y :: R.toList)
      simp only [greedyScan]
      exact greedyScan_subset G (greedyStep G ∅ z) (y :: R.toList) hzstep
    simpa [greedyOutput] using hzlist
  have hynot : y ∉ greedyOutput G l := by
    intro hyout
    exact (greedyOutput_maximal G horder).2.1 hzout hyout (G.adj_symm hyz)
  have hnsel : l ∉ ordersSelecting G y := by
    intro h
    exact hynot (Finset.mem_filter.mp h).2
  exact ⟨l, hfirst, hnsel⟩
end GreedyUniformity
