-- Prove2me | solution 1 for GlobalTheory.GlueRat.unit_eq_of_germ
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T06:29:28.700839+00:00
-- url     : https://prove2.me/submissions/d4e106b3-2060-4d36-80ec-5649cc5f5a14

import Mathlib
set_option maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open Classical
noncomputable section
variable {S : Scheme.{0}} [IsIntegral S]

theorem solution {V : S.Opens} {a b : Γ(S, V)ˣ}
    (h : ∀ hg : genericPoint S ∈ V, S.presheaf.germ V (genericPoint S) hg (a : Γ(S, V)) =
      S.presheaf.germ V (genericPoint S) hg (b : Γ(S, V))) : a = b := by
  by_cases hg : genericPoint S ∈ V
  · exact Units.ext (germ_injective_of_isIntegral (X := S) _ hg (h hg))
  · have hV : V = ⊥ := by
      have := (genericPoint_spec S).mem_open_set_iff V.isOpen
      apply TopologicalSpace.Opens.ext
      by_contra hne
      apply hg
      have h2 : genericPoint S ∈ (V : Set S) := by
        rw [this]
        simpa [Set.nonempty_iff_ne_empty] using hne
      exact h2
    subst hV
    have hT := S.sheaf.isTerminalOfEqEmpty (C := CommRingCat) (U := (⊥ : S.Opens)) rfl
    have : Subsingleton Γ(S, (⊥ : S.Opens)) := CommRingCat.subsingleton_of_isTerminal hT
    exact Subsingleton.elim a b
