-- Prove2me | solution 1 for GreedyUniformity.ordersSelecting_card_eq_sum_fibreCount
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:59:47.60307+00:00
-- url     : https://prove2.me/submissions/ef1a9220-0b31-4a63-a1d2-59ff7f0e76f4

module
public import Definitions.hex_20.hex_f9.Def_GreedyUniformity_Pendant
public import Definitions.hex_08.hex_0c.Def_GreedyUniformity_Marginal
public import Theorems.hex_2c.hex_2f.Thm_GreedyUniformity_greedyOutput_maximal
public import Theorems.hex_2e.hex_2f.Thm_GreedyUniformity_mem_maximalIndependentSetsContaining_iff
public import Theorems.hex_da.hex_ad.Thm_GreedyUniformity_mem_maximalIndependentSetsExcluding_iff
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
public import Theorems.hex_22.hex_d4.Thm_GreedyUniformity_mem_vertexOrders_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSetsContaining_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSetsExcluding_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff



set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution
    (G : SimpleGraph V) (y : V) :
    (ordersSelecting G y).card =
      ∑ I ∈ maximalIndependentSetsContaining G y, fibreCount G I := by
  classical
  have hfilter :
      ((vertexOrders (V := V)).filter fun l =>
        greedyOutput G l ∈ maximalIndependentSetsContaining G y) =
        ordersSelecting G y := by
    ext l
    simp only [Finset.mem_filter, ordersSelecting]
    constructor
    · rintro ⟨hl, hout⟩
      exact ⟨hl, (mem_maximalIndependentSetsContaining_iff G).1 hout |>.2⟩
    · rintro ⟨hl, hy⟩
      have horder : IsVertexOrder l := (mem_vertexOrders_iff).1 hl
      exact ⟨hl, (mem_maximalIndependentSetsContaining_iff G).2
        ⟨greedyOutput_maximal G horder, hy⟩⟩
  have hsum :=
    Finset.sum_card_fiberwise_eq_card_filter
      (vertexOrders (V := V))
      (maximalIndependentSetsContaining G y)
      (greedyOutput G)
  calc
    (ordersSelecting G y).card =
        (((vertexOrders (V := V)).filter fun l =>
          greedyOutput G l ∈ maximalIndependentSetsContaining G y).card) := by
            rw [hfilter]
    _ = ∑ I ∈ maximalIndependentSetsContaining G y,
          (((vertexOrders (V := V)).filter fun l =>
            greedyOutput G l = I).card) := hsum.symm
    _ = ∑ I ∈ maximalIndependentSetsContaining G y, fibreCount G I := by
          rfl
end GreedyUniformity
