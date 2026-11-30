-- Prove2me | solution 1 for ConLeche.SetTheory.Subset.trans
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T03:15:58.581147+00:00
-- url     : https://prove2.me/submissions/1d3e978e-11f2-4575-b2fd-1f7e4839409a

import Definitions.hex_ba.hex_24.Def_conleche_set_theory_core
import Mathlib
import Mathlib.Tactic

namespace ConLeche.SetTheory

universe u

theorem _root_.solution {V : Type u} [ConLeche.SetTheory V] {x y z : V}
    (h₁ : x ⊆ˢ y) (h₂ : y ⊆ˢ z) : x ⊆ˢ z  := by
  intros
  tauto


end ConLeche.SetTheory
