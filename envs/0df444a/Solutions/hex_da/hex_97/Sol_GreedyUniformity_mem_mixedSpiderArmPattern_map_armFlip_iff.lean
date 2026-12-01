-- Prove2me | solution 1 for GreedyUniformity.mem_mixedSpiderArmPattern_map_armFlip_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:11:27.457951+00:00
-- url     : https://prove2.me/submissions/dc9002ce-7c2e-4527-a812-de2373d27c27

module
public import Definitions.hex_dd.hex_bc.Def_GreedyUniformity_MixedSpiderBiasFormula
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Definitions.hex_10.hex_e2.Def_GreedyUniformity_MixedSpiderOrderCount
public import Theorems.hex_8d.hex_83.Thm_GreedyUniformity_precedes_map_equiv_iff
public import Theorems.hex_7c.hex_77.Thm_GreedyUniformity_precedes_reverse_iff_not
public import Theorems.hex_e4.hex_0b.Thm_GreedyUniformity_mixedSpiderArmFlip_center
public import Theorems.hex_34.hex_94.Thm_GreedyUniformity_mixedSpiderArmFlip_leaf
public import Theorems.hex_12.hex_4a.Thm_GreedyUniformity_mem_mixedSpiderArmPattern_iff
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
public import Theorems.hex_a8.hex_74.Thm_GreedyUniformity_mixedSpider_adj_center_inner
public import Theorems.hex_d5.hex_8e.Thm_GreedyUniformity_mixedSpider_adj_center_leaf
public import Theorems.hex_ef.hex_3f.Thm_GreedyUniformity_mixedSpider_adj_inner_center
public import Theorems.hex_7d.hex_8d.Thm_GreedyUniformity_mixedSpider_adj_inner_outer_iff
public import Theorems.hex_97.hex_c1.Thm_GreedyUniformity_mixedSpider_adj_leaf_center
public import Theorems.hex_62.hex_ba.Thm_GreedyUniformity_mixedSpider_adj_outer_inner_iff
public import Theorems.hex_dc.hex_5a.Thm_GreedyUniformity_mixedSpider_not_adj_center_outer
public import Theorems.hex_b2.hex_7b.Thm_GreedyUniformity_mixedSpider_not_adj_inner_leaf
public import Theorems.hex_a7.hex_84.Thm_GreedyUniformity_mixedSpider_not_adj_outer_leaf
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff
attribute [local simp] GreedyUniformity.mixedSpider_adj_center_inner
attribute [local simp] GreedyUniformity.mixedSpider_adj_center_leaf
attribute [local simp] GreedyUniformity.mixedSpider_adj_inner_center
attribute [local simp] GreedyUniformity.mixedSpider_adj_inner_outer_iff
attribute [local simp] GreedyUniformity.mixedSpider_adj_leaf_center
attribute [local simp] GreedyUniformity.mixedSpider_adj_outer_inner_iff
attribute [local simp] GreedyUniformity.mixedSpider_not_adj_center_outer
attribute [local simp] GreedyUniformity.mixedSpider_not_adj_inner_leaf
attribute [local simp] GreedyUniformity.mixedSpider_not_adj_outer_leaf


attribute [local simp] GreedyUniformity.mixedSpiderArmFlip_center
attribute [local simp] GreedyUniformity.mixedSpiderArmFlip_leaf
attribute [local simp] GreedyUniformity.mem_mixedSpiderArmPattern_iff

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {k l : ℕ}
namespace GreedyUniformity
theorem _root_.solution
    {order : List (MixedSpiderVertex k l)}
    (horder : IsVertexOrder order)
    (D : Finset (Fin k)) (i : Fin k) :
    i ∈ mixedSpiderArmPattern (order.map (mixedSpiderArmFlip (l := l) D)) ↔
      ((i ∈ D ∧ i ∉ mixedSpiderArmPattern order) ∨
        (i ∉ D ∧ i ∈ mixedSpiderArmPattern order)) := by
  classical
  rw [mem_mixedSpiderArmPattern_iff]
  by_cases hiD : i ∈ D
  · have hmap :
        Precedes (order.map (mixedSpiderArmFlip (l := l) D))
            (inner i) (outer i) ↔
          Precedes order (outer i) (inner i) := by
      simpa [mixedSpiderArmFlip, hiD] using
        (precedes_map_equiv_iff
          (mixedSpiderArmFlip (l := l) D) order (outer i) (inner i))
    rw [hmap, precedes_reverse_iff_not horder
      (by simp : (inner i : MixedSpiderVertex k l) ≠ outer i)]
    simp [mem_mixedSpiderArmPattern_iff, hiD]
  · have hmap :
        Precedes (order.map (mixedSpiderArmFlip (l := l) D))
            (inner i) (outer i) ↔
          Precedes order (inner i) (outer i) := by
      simpa [mixedSpiderArmFlip, hiD] using
        (precedes_map_equiv_iff
          (mixedSpiderArmFlip (l := l) D) order (inner i) (outer i))
    rw [hmap]
    simp [mem_mixedSpiderArmPattern_iff, hiD]
end GreedyUniformity
