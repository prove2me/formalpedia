-- Prove2me | solution 1 for GreedyUniformity.mixedSpider_adj_inner_center
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:56:45.228673+00:00
-- url     : https://prove2.me/submissions/e047a811-95c6-4b48-a202-47df95a741d2

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_41.hex_94.Def_GreedyUniformity_MixedSpider
public import Theorems.hex_a8.hex_74.Thm_GreedyUniformity_mixedSpider_adj_center_inner
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff


attribute [local simp] GreedyUniformity.mixedSpider_adj_center_inner

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
namespace GreedyUniformity
theorem _root_.solution
    {k l : ℕ} (i : Fin k) :
    (mixedSpider k l).Adj (.inner i) .center := by
  simpa [SimpleGraph.adj_comm] using
    (mixedSpider_adj_center_inner (k := k) (l := l) i)
end GreedyUniformity
