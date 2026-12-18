-- Prove2me | solution 1 for P08_ClosedExtensionIffAvoidsReachable
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T08:21:20.50619+00:00
-- url     : https://prove2.me/submissions/d8144ae5-053b-4e6a-9ecf-349c1d7a0945

import Definitions.hex_77.hex_bb.Def_P08_ReachabilityClosure

namespace FixedCutProjection

variable {V : Type*}

theorem path_preserves_closed {R : V → V → Prop} {S : Set V}
    (hclosed : ∀ ⦃x y⦄, x ∈ S → R x y → y ∈ S) :
    ∀ ⦃x y⦄, Path R x y → x ∈ S → y ∈ S := by
  intro x y hpath
  induction hpath with
  | refl => intro hx; exact hx
  | cons hxy hEdge ih => intro hx; exact hclosed (ih hx) hEdge

theorem extendable_iff_no_forbidden_reachable
    (R : V → V → Prop) (yes no : Set V) :
    (∃ S : Set V,
      yes ⊆ S ∧
      (∀ ⦃x y⦄, x ∈ S → R x y → y ∈ S) ∧
      (∀ x, x ∈ S → x ∈ no → False)) ↔
    ∀ y, y ∈ no → y ∉ reachFrom R yes := by
  constructor
  · rintro ⟨S, hyes, hclosed, hdisjoint⟩ y hyno ⟨x, hx, hpath⟩
    exact hdisjoint y (path_preserves_closed hclosed hpath (hyes hx)) hyno
  · intro h
    refine ⟨reachFrom R yes, ?_, ?_, ?_⟩
    · intro x hx
      exact ⟨x, hx, Path.refl x⟩
    · intro x y hx hxy
      rcases hx with ⟨z, hz, hpath⟩
      exact ⟨z, hz, Path.cons hpath hxy⟩
    · intro x hx hyno
      exact h x hyno hx

end FixedCutProjection

theorem solution {V : Type*} (R : V → V → Prop) (yes no : Set V) :
    (∃ S : Set V,
      yes ⊆ S ∧
      (∀ ⦃x y⦄, x ∈ S → R x y → y ∈ S) ∧
      (∀ x, x ∈ S → x ∈ no → False)) ↔
    ∀ y, y ∈ no → y ∉ FixedCutProjection.reachFrom R yes :=
  FixedCutProjection.extendable_iff_no_forbidden_reachable R yes no

#print axioms solution
