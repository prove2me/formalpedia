-- Prove2me | solution 1 for GreedyUniformity.uniformFibres_of_card_le_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:02:02.149016+00:00
-- url     : https://prove2.me/submissions/3f418570-d464-4e33-a8e4-263a7792314a

module
public import Definitions.hex_65.hex_03.Def_GreedyUniformity_TreeA
public import Definitions.hex_75.hex_94.Def_GreedyUniformity_TheoremA
public import Theorems.hex_b3.hex_db.Thm_GreedyUniformity_fibreCount_pos_of_maximal
public import Theorems.hex_da.hex_91.Thm_GreedyUniformity_fibre_mem_iff
public import Theorems.hex_2e.hex_2f.Thm_GreedyUniformity_mem_maximalIndependentSetsContaining_iff
public import Theorems.hex_da.hex_ad.Thm_GreedyUniformity_mem_maximalIndependentSetsExcluding_iff
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
public import Theorems.hex_22.hex_d4.Thm_GreedyUniformity_mem_vertexOrders_iff
public import Theorems.hex_64.hex_c4.Thm_GreedyUniformity_vertexOrders_card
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
    (G : SimpleGraph V) (hcard : Fintype.card V ≤ 2) :
    UniformFibres G := by
  classical
  have horders : (vertexOrders (V := V)).card ≤ 2 := by
    rw [vertexOrders_card]
    have hcases :
        Fintype.card V = 0 ∨ Fintype.card V = 1 ∨ Fintype.card V = 2 := by
      omega
    rcases hcases with h0 | h1 | h2
    · simp [h0]
    · simp [h1]
    · simp [h2]
  intro I J hI hJ
  by_cases hIJ : I = J
  · simpa [hIJ]
  have hposI := fibreCount_pos_of_maximal G hI
  have hposJ := fibreCount_pos_of_maximal G hJ
  have hdis : Disjoint (fibre G I) (fibre G J) := by
    rw [Finset.disjoint_left]
    intro l hlI hlJ
    have houtI := (fibre_mem_iff G I l).1 hlI |>.2
    have houtJ := (fibre_mem_iff G J l).1 hlJ |>.2
    exact hIJ (houtI.symm.trans houtJ)
  have hunion :
      fibre G I ∪ fibre G J ⊆ vertexOrders (V := V) := by
    intro l hl
    rcases Finset.mem_union.mp hl with hlI | hlJ
    · exact (mem_vertexOrders_iff).2 ((fibre_mem_iff G I l).1 hlI |>.1)
    · exact (mem_vertexOrders_iff).2 ((fibre_mem_iff G J l).1 hlJ |>.1)
  have hle := Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint hdis] at hle
  have hsum :
      fibreCount G I + fibreCount G J ≤ 2 := by
    exact le_trans (by simpa [fibreCount] using hle) horders
  omega
end GreedyUniformity
