-- Prove2me | solution 1 for P2M_DirectedMap_Dihomotopy_hcomp__range_10946f34ad21
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:29:25.04156+00:00
-- url     : https://prove2.me/submissions/23921199-5e21-48f0-a6e8-58ee28d1a8df

import Definitions.hex_5c.hex_7a.Def_Lean4_directed_homotopy
import Definitions.hex_64.hex_ac.Def_Lean4_dihomotopy_flip
import Theorems.hex_1c.hex_09.Thm_P2M_DirectedMap_Dihomotopy_hcomp__apply_630b54ac2032

set_option autoImplicit true
universe u v
open DirectedSpace DirectedUnitInterval unitIAux DirectedMap
open scoped unitInterval
noncomputable section
open DirectedMap
open DirectedMap.Dihomotopy
variable {X : dTopCat} {f g : D(I, X)}
variable {x₀ x₁ x₂ y₀ y₁ y₂ : X}
variable {p₀ : Dipath x₀ x₁} {p₁ : Dipath x₁ x₂} {q₀ : Dipath y₀ y₁} {q₁ : Dipath y₁ y₂}
namespace DirectedMap.Dihomotopy
theorem _root_.solution (F : Dihomotopy p₀.toDirectedMap q₀.toDirectedMap) (G : Dihomotopy p₁.toDirectedMap q₁.toDirectedMap)
  (h : (F.eval_at_right 1).toDirectedMap = (G.eval_at_right 0).toDirectedMap) :
    Set.range (hcomp' F G h) ⊆ Set.range F ∪ Set.range G := fun z ⟨⟨t₁, t₂⟩, ht⟩ =>  by
  rw [hcomp'_apply] at ht
  split_ifs at ht with h
  · left
    constructor
    exact ht
  · right
    constructor
    exact ht
end DirectedMap.Dihomotopy
