-- Prove2me | solution 1 for GreedyUniformity.isMaximalIndependent_mixedSpider_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:08:23.131301+00:00
-- url     : https://prove2.me/submissions/f5f41140-a36f-4837-83e4-3967c4f87570

module
public import Definitions.hex_41.hex_94.Def_GreedyUniformity_MixedSpider
public import Definitions.hex_dd.hex_bd.Def_GreedyUniformity_MixedSpiderMIS
public import Theorems.hex_6e.hex_13.Thm_GreedyUniformity_mixedSpiderCenterSet_maximal
public import Theorems.hex_ac.hex_81.Thm_GreedyUniformity_mixedSpiderNoncenterSet_maximal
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



set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}
namespace GreedyUniformity
theorem _root_.solution
    (hl : 0 < l) (I : Finset (MixedSpiderVertex k l)) :
    IsMaximalIndependent (mixedSpider k l) I ↔
      I = mixedSpiderCenterSet k l ∨
        ∃ S : Finset (Fin k), I = mixedSpiderNoncenterSet (l := l) S := by
  constructor
  · intro hI
    by_cases hc : center ∈ I
    · left
      have hinner : ∀ i : Fin k, inner i ∉ I := by
        intro i hi
        exact hI.2.1 hc hi (by simp)
      have hleaf : ∀ r : Fin l, leaf r ∉ I := by
        intro r hr
        exact hI.2.1 hc hr (by simp)
      have houter : ∀ i : Fin k, outer i ∈ I := by
        intro i
        by_contra ho
        rcases hI.2.2 (by simp) ho with ⟨u, hu, hadj⟩
        have huEq : u = inner i := (mixedSpider_adj_outer_iff u i).1 hadj
        subst u
        exact hinner i hu
      ext w
      cases w with
      | center => simp [hc]
      | inner i => simp [hinner i]
      | outer i => simp [houter i]
      | leaf r => simp [hleaf r]
    · right
      let S : Finset (Fin k) := Finset.univ.filter fun i => inner i ∈ I
      have houter :
          ∀ i : Fin k, outer i ∈ I ↔ inner i ∉ I := by
        intro i
        constructor
        · intro ho hi
          exact hI.2.1 hi ho ((mixedSpider_adj_inner_outer_iff i i).2 rfl)
        · intro hi
          by_contra ho
          rcases hI.2.2 (by simp) ho with ⟨u, hu, hadj⟩
          have huEq : u = inner i := (mixedSpider_adj_outer_iff u i).1 hadj
          subst u
          exact hi hu
      have hleaf : ∀ r : Fin l, leaf r ∈ I := by
        intro r
        by_contra hr
        rcases hI.2.2 (by simp) hr with ⟨u, hu, hadj⟩
        have huEq : u = center := (mixedSpider_adj_leaf_iff u r).1 hadj
        subst u
        exact hc hu
      refine ⟨S, ?_⟩
      ext w
      cases w with
      | center => simp [hc]
      | inner i => simp [S]
      | outer i => simp [mixedSpiderNoncenterSet, S, houter i]
      | leaf r => simp [hleaf r]
  · rintro (rfl | ⟨S, rfl⟩)
    · exact mixedSpiderCenterSet_maximal
    · exact mixedSpiderNoncenterSet_maximal hl S
end GreedyUniformity
