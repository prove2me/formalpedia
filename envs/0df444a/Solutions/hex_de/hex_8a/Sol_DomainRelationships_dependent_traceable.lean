-- Prove2me | solution 1 for DomainRelationships.dependent_traceable
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T18:47:42.958848+00:00
-- url     : https://prove2.me/submissions/0a749404-267e-433f-bc06-e27db796f12c

import Mathlib
import Definitions.hex_e2.hex_0d.Def_DomainRelationships_Defs
namespace DomainRelationships
open Set TopologicalSpace
theorem _root_.solution (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Continuous f) (hopen : IsOpenMap f) (hsurj : Function.Surjective f) :
    Traceable X Y {p : X × Y | p.2 = f p.1} := by
  refine ⟨fun U hU => ⟨U ×ˢ univ, hU.prod isOpen_univ, ?_⟩, fun U hU => ⟨univ ×ˢ U, isOpen_univ.prod hU, ?_⟩⟩
  · ext x
    constructor
    · intro hx; exact ⟨(x, f x), ⟨⟨hx, trivial⟩, rfl⟩, rfl⟩
    · rintro ⟨p, ⟨⟨hp, -⟩, -⟩, rfl⟩; exact hp
  · ext y
    constructor
    · intro hy
      obtain ⟨x, rfl⟩ := hsurj y
      exact ⟨(x, f x), ⟨⟨trivial, hy⟩, rfl⟩, rfl⟩
    · rintro ⟨p, ⟨⟨-, hp⟩, -⟩, rfl⟩; exact hp
end DomainRelationships
