-- Prove2me | solution 1 for GreedyUniformity.precedes_or_precedes_of_isVertexOrder_firstIn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:57:08.314254+00:00
-- url     : https://prove2.me/submissions/cd380f01-d02a-40c4-9f73-016633eb9aa6

module
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Mathlib.Order.WellFounded
public import Definitions.hex_fb.hex_d6.Def_GreedyUniformity_FirstInFinset
public import Theorems.hex_d5.hex_5d.Thm_GreedyUniformity_isVertexOrder_complete
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
public import Theorems.hex_d1.hex_ab.Thm_GreedyUniformity_precedes_append_of_mem
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff



set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution
    {order : List V} (horder : IsVertexOrder order)
    {a b : V} (hab : a ≠ b) :
    Precedes order a b ∨ Precedes order b a := by
  have ha : a ∈ order := isVertexOrder_complete horder a
  have hb : b ∈ order := isVertexOrder_complete horder b
  rcases List.append_of_mem ha with ⟨p, q, rfl⟩
  have hb' : b ∈ p ∨ b = a ∨ b ∈ q := by
    simpa using hb
  rcases hb' with hbp | hba | hbq
  · right
    exact precedes_append_of_mem hbp (by simp)
  · exact (hab hba.symm).elim
  · left
    rcases List.append_of_mem hbq with ⟨q₁, q₂, rfl⟩
    refine ⟨p, q₁, q₂, ?_⟩
    simp [List.append_assoc]
end GreedyUniformity
