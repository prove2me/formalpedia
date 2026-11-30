-- Prove2me | solution 3 for Scott1980.Neighborhood.Lindenbaum.range_toSet
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T05:22:17.881558+00:00
-- url     : https://prove2.me/submissions/db6db078-563c-429e-ada4-7dfe1ab9e0d3

import Definitions.hex_3e.hex_30.Def_Scott1980_Neighborhood_Exercise813a
import Definitions.hex_b6.hex_c6.Def_Scott1980_Neighborhood_Exercise813b
import Mathlib.Tactic
set_option maxHeartbeats 1000000

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
theorem _root_.solution : Set.range Lindenbaum.toSet = {X | GeneratedBy generator X}  := by
  have fwd : ∀ φ, GeneratedBy generator (evalSet φ) := by
    intro φ
    induction φ with
    | var i => exact GeneratedBy.of i
    | bot => show GeneratedBy generator (∅ : Set ℕ); rw [← Set.compl_univ]; exact GeneratedBy.compl GeneratedBy.univ
    | top => exact GeneratedBy.univ
    | neg φ ih => exact GeneratedBy.compl ih
    | and φ ψ ih1 ih2 => exact GeneratedBy.inter ih1 ih2
    | or φ ψ ih1 ih2 => exact GeneratedBy.union ih1 ih2
  have bwd : ∀ X, GeneratedBy generator X → ∃ φ, evalSet φ = X := by
    intro X hX
    induction hX with
    | of i => exact ⟨.var i, rfl⟩
    | univ => exact ⟨.top, rfl⟩
    | inter _ _ ih1 ih2 =>
      obtain ⟨a, rfl⟩ := ih1; obtain ⟨b, rfl⟩ := ih2; exact ⟨.and a b, rfl⟩
    | union _ _ ih1 ih2 =>
      obtain ⟨a, rfl⟩ := ih1; obtain ⟨b, rfl⟩ := ih2; exact ⟨.or a b, rfl⟩
    | compl _ ih =>
      obtain ⟨a, rfl⟩ := ih; exact ⟨.neg a, rfl⟩
  ext X
  constructor
  · rintro ⟨a, rfl⟩
    induction a using Quotient.inductionOn with
    | h φ => exact fwd φ
  · intro hX
    obtain ⟨φ, h⟩ := bwd X hX
    exact ⟨Quotient.mk formulaSetoid φ, h⟩

